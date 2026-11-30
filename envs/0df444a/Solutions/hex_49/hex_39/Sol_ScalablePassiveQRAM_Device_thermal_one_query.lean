-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.thermal_one_query
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:04.106446+00:00
-- url     : https://prove2.me/submissions/1fa30f02-642a-40e7-a95d-1871e030fd13

import Theorems.hex_08.hex_c3.Thm_ScalablePassiveQRAM_Device_thermal_gibbs_vacancy
import Theorems.hex_d8.hex_e8.Thm_ScalablePassiveQRAM_Device_thermal_vacuum_block
import Theorems.hex_d5.hex_1b.Thm_ScalablePassiveQRAM_Device_thermal_pair_action
import Theorems.hex_71.hex_44.Thm_ScalablePassiveQRAM_Device_thermal_query_channel
import Theorems.hex_a5.hex_aa.Thm_ScalablePassiveQRAM_Device_thermal_aux_density
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit
import Mathlib

open scoped BigOperators Matrix Kronecker ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device.ThermOneQ
open ScalablePassiveQRAM.Device

lemma apply_sub {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : WildeQIT.QChannel a b)
    (A B : Op a) : N.apply (A - B) = N.apply A - N.apply B := by
  simp only [WildeQIT.QChannel.apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma apply_sum_smul {a b ι : Type} [Fintype a] [Fintype b] [DecidableEq a] [Fintype ι]
    (N : WildeQIT.QChannel a b) (c : ι → ℂ) (B : ι → Op a) :
    N.apply (∑ i, c i • B i) = ∑ i, c i • N.apply (B i) := by
  simp only [WildeQIT.QChannel.apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma apply_sum' {a b ι : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : WildeQIT.QChannel a b) (t : Finset ι) (A : ι → Op a) :
    N.apply (∑ i ∈ t, A i) = ∑ i ∈ t, N.apply (A i) := by
  simp only [WildeQIT.QChannel.apply, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

lemma apply_smul {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : WildeQIT.QChannel a b) (c : ℂ) (A : Op a) : N.apply (c • A) = c • N.apply A := by
  simp only [WildeQIT.QChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma extend_sub {a b r : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : WildeQIT.QChannel a b)
    (A B : Op (r × a)) : extend N.apply (A - B) = extend N.apply A - extend N.apply B := by
  ext u v
  show N.apply (Matrix.of fun i j => (A - B) (u.1, i) (v.1, j)) u.2 v.2 =
    N.apply (Matrix.of fun i j => A (u.1, i) (v.1, j)) u.2 v.2 -
      N.apply (Matrix.of fun i j => B (u.1, i) (v.1, j)) u.2 v.2
  rw [← Matrix.sub_apply, ← apply_sub]
  congr 3

/-- the permutation implementing the ideal query on `Logical × r` -/
def perm (n : ℕ) (D : Database n) (r : Type) [DecidableEq r] : Matrix (Logical n × r) (Logical n × r) ℂ :=
  Matrix.of fun i k => if k = ((i.1.1, xor i.1.2 (D i.1.1)), i.2) then 1 else 0

lemma perm_iso (n : ℕ) (D : Database n) (r : Type) [Fintype r] [DecidableEq r] :
    (perm n D r)ᴴ * perm n D r = 1 := by
  classical
  ext k l
  simp only [perm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  have e : ∀ i : Logical n × r, (k = ((i.1.1, xor i.1.2 (D i.1.1)), i.2)) ↔
      (i = ((k.1.1, xor k.1.2 (D k.1.1)), k.2)) := by
    rintro ⟨⟨x, b⟩, a⟩
    obtain ⟨⟨x', b'⟩, a'⟩ := k
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; simp
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨⟨x', b'⟩, a'⟩ := k
  obtain ⟨⟨x, b⟩, a⟩ := l
  simp only [Prod.mk.injEq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  by_cases h : x = x' ∧ b = b' ∧ a = a'
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp
  · have h' : ¬ ((x' = x ∧ b' = b) ∧ a' = a) := by
      rintro ⟨⟨h1, h2⟩, h3⟩; exact h ⟨h1.symm, h2.symm, h3.symm⟩
    rw [if_neg h']
    split_ifs with h2
    · exfalso; obtain ⟨⟨h1, h3⟩, h4⟩ := h2; exact h ⟨h1, h3, h4⟩
    · rfl

lemma conj_perm (n : ℕ) (D : Database n) (r : Type) [Fintype r] [DecidableEq r]
    (X : Op (Logical n × r)) (i j : Logical n × r) :
    conjugate (perm n D r) X i j = X ((i.1.1, xor i.1.2 (D i.1.1)), i.2) ((j.1.1, xor j.1.2 (D j.1.1)), j.2) := by
  classical
  simp only [conjugate, perm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]


local instance thOneQSDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thOneQSDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def vacP (n : ℕ) (x : Address n) : Op (AuxBasis n) :=
  Matrix.diagonal (fun a : AuxBasis n =>
    if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
    then (1:ℂ) else 0)

def blk (n : ℕ) (ρ : Op (AuxBasis n)) (l l' : Logical n) : Op (Logical n × AuxBasis n) :=
  Matrix.of fun i j => if i.1 = l ∧ j.1 = l' then (vacP n l.1 * ρ * vacP n l'.1) i.2 j.2 else 0

lemma block_action (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω) (D : Database n)
    (l l' : Logical n) :
    thermalQuery n Ω Δ D (blk n (thermalAux n Ω Δ β D) l l') =
      blk n (thermalAux n Ω Δ β D) (l.1, xor l.2 (D l.1)) (l'.1, xor l'.2 (D l'.1)) := by
  obtain ⟨ω, h1, h2⟩ := thermal_vacuum_block n hn Ω Δ β hΩ D l.1 l'.1
  have h3 := thermal_pair_action n hn Ω Δ hΩ D l.1 l'.1 l.2 l'.2 ω h2
  have e1 : vacP n l.1 * thermalAux n Ω Δ β D * vacP n l'.1 =
      (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n l.1 l'.1) =>
            if a = outsideConfig n l.1 l'.1 o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n l.1 l'.1) =>
            if a = outsideConfig n l.1 l'.1 o then (1:ℂ) else 0).conjTranspose := by
    unfold vacP; convert h1 using 3
  unfold blk
  simp only [e1]
  simp only [Prod.mk.eta] at h3
  convert h3 using 4

lemma vacP_apply (n : ℕ) (x : Address n) (ρ : Op (AuxBasis n)) (y : Address n) (a a' : AuxBasis n) :
    (vacP n x * ρ * vacP n y) a a' =
      (if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
        then (1:ℂ) else 0) * ρ a a' *
      (if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n y → a' q = false
        then (1:ℂ) else 0) := by
  unfold vacP
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- the exact action on the good part -/
lemma exact_good (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω) (D : Database n)
    (R : Type) [Fintype R] [DecidableEq R] (η : Op (R × Logical n))
    (N : WildeQIT.QChannel (Logical n × AuxBasis n) (Logical n × AuxBasis n))
    (hN : ∀ X, thermalQuery n Ω Δ D X = N.apply X) (M : Op (R × (Logical n × AuxBasis n)))
    (hM : ∀ i j, M i j = η (i.1, i.2.1) (j.1, j.2.1) *
      (vacP n i.2.1.1 * thermalAux n Ω Δ β D * vacP n j.2.1.1) i.2.2 j.2.2) :
    extend N.apply M = Matrix.of fun i j =>
      M (i.1, ((i.2.1.1, xor i.2.1.2 (D i.2.1.1)), i.2.2))
        (j.1, ((j.2.1.1, xor j.2.1.2 (D j.2.1.1)), j.2.2)) := by
  ext u v
  set ρ := thermalAux n Ω Δ β D
  have hY : (Matrix.of fun i j => M (u.1, i) (v.1, j)) =
      ∑ l : Logical n, ∑ l' : Logical n, η (u.1, l) (v.1, l') • blk n ρ l l' := by
    ext i j
    rw [Matrix.of_apply, hM]
    simp only [Matrix.sum_apply, Matrix.smul_apply, blk, smul_eq_mul, mul_ite,
      mul_zero]
    rw [Finset.sum_eq_single i.1, Finset.sum_eq_single j.1]
    · simp
    · intro l' _ hl'; simp [Ne.symm hl']
    · simp
    · intro l _ hl
      refine Finset.sum_eq_zero (fun l' _ => ?_)
      simp [Ne.symm hl]
    · simp
  show N.apply (Matrix.of fun i j => M (u.1, i) (v.1, j)) u.2 v.2 = _
  rw [hY]
  have e2 : ∀ l l', N.apply (blk n ρ l l') = blk n ρ (l.1, xor l.2 (D l.1)) (l'.1, xor l'.2 (D l'.1)) := by
    intro l l'
    rw [← hN]
    exact block_action n hn Ω Δ β hΩ D l l'
  have e3 : N.apply (∑ l : Logical n, ∑ l' : Logical n, η (u.1, l) (v.1, l') • blk n ρ l l') =
      ∑ l : Logical n, ∑ l' : Logical n, η (u.1, l) (v.1, l') •
        blk n ρ (l.1, xor l.2 (D l.1)) (l'.1, xor l'.2 (D l'.1)) := by
    simp only [apply_sum', apply_smul, e2]
  rw [e3, Matrix.of_apply, hM]
  have hl : ∀ (z l : Logical n), (z = (l.1, xor l.2 (D l.1))) ↔ (l = (z.1, xor z.2 (D z.1))) := by
    rintro ⟨z1, z2⟩ ⟨l1, l2⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; simp
  simp only [Matrix.sum_apply, Matrix.smul_apply, blk, Matrix.of_apply, smul_eq_mul, hl, ite_and,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single (u.2.1.1, xor u.2.1.2 (D u.2.1.1))]
  · rw [Finset.sum_eq_single (v.2.1.1, xor v.2.1.2 (D v.2.1.1))]
    · simp
    · intro l' _ hl'
      have : ¬ v.2.1 = (l'.1, xor l'.2 (D l'.1)) := fun h => hl' ((hl _ _).mp h)
      simp [this]
    · simp
  · intro l _ hl'
    refine Finset.sum_eq_zero (fun l' _ => ?_)
    have : ¬ u.2.1 = (l.1, xor l.2 (D l.1)) := fun h => hl' ((hl _ _).mp h)
    simp [this]
  · simp

lemma tensor_density {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] (η : Op (a × b)) (ρ : Op c)
    (hη : WildeQIT.IsDensityOperator η) (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (Matrix.of fun (i j : a × (b × c)) =>
      η (i.1, i.2.1) (j.1, j.2.1) * ρ i.2.2 j.2.2) := by
  have he : (Matrix.of fun (i j : a × (b × c)) => η (i.1, i.2.1) (j.1, j.2.1) * ρ i.2.2 j.2.2) =
      (η ⊗ₖ ρ).submatrix (fun i => ((i.1, i.2.1), i.2.2)) (fun i => ((i.1, i.2.1), i.2.2)) := by
    ext i j; simp [Matrix.kroneckerMap_apply]
  rw [he]
  refine ⟨(hη.1.kronecker hρ.1).submatrix _, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  have h1 := hη.2
  have h2 := hρ.2
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] at h1 h2
  simp_rw [← Finset.mul_sum, h2, mul_one]
  exact h1

lemma proj_herm {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (Matrix.diagonal fun i => if p i then (1:ℂ) else 0)ᴴ =
      Matrix.diagonal fun i => if p i then (1:ℂ) else 0 := by
  rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp only [Pi.star_apply]
  split_ifs <;> simp

lemma proj_idem {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (Matrix.diagonal fun i => if p i then (1:ℂ) else 0) *
      (Matrix.diagonal fun i => if p i then (1:ℂ) else 0) =
      Matrix.diagonal fun i => if p i then (1:ℂ) else 0 := by
  rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp

end ScalablePassiveQRAM.Device.ThermOneQ

open ScalablePassiveQRAM.Device
local instance thOneQ2Decidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thOneQ2DecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω)
    (hg : 0 < Δ - kappa n Ω) (D : Database n) (R : Type) [Fintype R] [DecidableEq R]
    (η : Op (R × Logical n)) (hη : WildeQIT.IsDensityOperator η) :
    WildeQIT.traceNorm (extend (thermalQuery n Ω Δ D) (Matrix.of fun (i j : R × (Logical n × AuxBasis n)) =>
        η (i.1, i.2.1) (j.1, j.2.1) * thermalAux n Ω Δ β D i.2.2 j.2.2) -
      Matrix.of fun (i j : R × (Logical n × AuxBasis n)) =>
        extend (idealQuery n D) η (i.1, i.2.1) (j.1, j.2.1) * thermalAux n Ω Δ β D i.2.2 j.2.2) ≤
      4 * Real.sqrt (footprintSize n * Real.exp (-β * (Δ - kappa n Ω))) := by
  set ρ := thermalAux n Ω Δ β D with hρdef
  set δ : ℝ := (footprintSize n : ℝ) * Real.exp (-β * (Δ - kappa n Ω)) with hδ
  have hρd : WildeQIT.IsDensityOperator ρ := thermal_aux_density n Ω Δ β D
  obtain ⟨N, hN⟩ := thermal_query_channel n Ω Δ D
  obtain ⟨TK1, TK2, TK3, TK4, TK5, TK6, TK7, TK8, TK9⟩ := trace_norm_toolkit
  set σ : Op (R × (Logical n × AuxBasis n)) := Matrix.of fun (i j : R × (Logical n × AuxBasis n)) =>
        η (i.1, i.2.1) (j.1, j.2.1) * ρ i.2.2 j.2.2 with hσ
  set Pm : Op (R × (Logical n × AuxBasis n)) := Matrix.diagonal fun i =>
    if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n i.2.1.1 → i.2.2 q = false
    then (1:ℂ) else 0 with hPm
  let Np : WildeQIT.QChannel (Logical n × AuxBasis n) (Logical n × AuxBasis n) :=
    ⟨Unit, fun _ => ThermOneQ.perm n D (AuxBasis n), by simpa using ThermOneQ.perm_iso n D (AuxBasis n)⟩
  have hΨ : ∀ M : Op (R × (Logical n × AuxBasis n)), extend Np.apply M = Matrix.of fun i j =>
      M (i.1, ((i.2.1.1, xor i.2.1.2 (D i.2.1.1)), i.2.2))
        (j.1, ((j.2.1.1, xor j.2.1.2 (D j.2.1.1)), j.2.2)) := by
    intro M; ext u v
    show Np.apply (Matrix.of fun i j => M (u.1, i) (v.1, j)) u.2 v.2 = _
    have : Np.apply (Matrix.of fun i j => M (u.1, i) (v.1, j)) =
        conjugate (ThermOneQ.perm n D (AuxBasis n)) (Matrix.of fun i j => M (u.1, i) (v.1, j)) := by
      simp [WildeQIT.QChannel.apply, conjugate, Np]
    rw [this, ThermOneQ.conj_perm]
    rfl
  have hT1 : extend (thermalQuery n Ω Δ D) σ = extend N.apply σ := by
    have : thermalQuery n Ω Δ D = N.apply := funext hN
    rw [this]
  have hT2 : (Matrix.of fun (i j : R × (Logical n × AuxBasis n)) =>
        extend (idealQuery n D) η (i.1, i.2.1) (j.1, j.2.1) * ρ i.2.2 j.2.2) = extend Np.apply σ := by
    rw [hΨ]; rfl
  have hex : extend N.apply (Pm * σ * Pm) = extend Np.apply (Pm * σ * Pm) := by
    rw [hΨ]
    apply ThermOneQ.exact_good n hn Ω Δ β hΩ D R η N hN
    intro i j
    rw [hPm, Matrix.mul_diagonal, Matrix.diagonal_mul, ThermOneQ.vacP_apply]
    simp only [hσ, Matrix.of_apply]
    ring
  have hσd : WildeQIT.IsDensityOperator σ := ThermOneQ.tensor_density η ρ hη hρd
  have hP1 : Pmᴴ = Pm := ThermOneQ.proj_herm _
  have hP2 : Pm * Pm = Pm := ThermOneQ.proj_idem _
  have hvac : ∀ x : Address n, 1 - δ ≤ (Matrix.diagonal (fun a : AuxBasis n =>
      if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
      then (1:ℂ) else 0) * ρ).trace.re := by
    intro x
    have := thermal_gibbs_vacancy n hn Ω Δ β hΩ hg D x
    convert this using 6
  have htrace : (Pm * σ).trace = ∑ r : R, ∑ l : Logical n, η (r, l) (r, l) *
      (Matrix.diagonal (fun a : AuxBasis n =>
        if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n l.1 → a q = false
        then (1:ℂ) else 0) * ρ).trace := by
    simp only [hPm, hσ, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.of_apply,
      Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun a _ => by ring))
  have hηd : ∀ k, 0 ≤ (η k k).re ∧ (η k k).im = 0 := by
    intro k
    have := hη.1.diag_nonneg (i := k)
    exact ⟨(Complex.nonneg_iff.mp this).1, ((Complex.nonneg_iff.mp this).2).symm⟩
  have hηtr : ∑ r : R, ∑ l : Logical n, (η (r, l) (r, l)).re = 1 := by
    have h := congrArg Complex.re hη.2
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type (f := fun k => η k k),
      Complex.re_sum, Complex.one_re] at h
    exact h
  have htr : 1 - δ ≤ (Pm * σ).trace.re := by
    rw [htrace, Complex.re_sum]
    calc 1 - δ = (∑ r : R, ∑ l : Logical n, (η (r, l) (r, l)).re) * (1 - δ) := by
          rw [hηtr, one_mul]
      _ = ∑ r : R, ∑ l : Logical n, (η (r, l) (r, l)).re * (1 - δ) := by
          simp only [Finset.sum_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [Complex.re_sum]
          refine Finset.sum_le_sum (fun l _ => ?_)
          rw [Complex.mul_re, (hηd (r, l)).2, zero_mul, sub_zero]
          exact mul_le_mul_of_nonneg_left (hvac l.1) (hηd (r, l)).1
  have hgent : WildeQIT.traceNorm (σ - Pm * σ * Pm) ≤ 2 * Real.sqrt δ := by
    refine (TK9 σ Pm hσd hP1 hP2).trans ?_
    gcongr
    linarith
  rw [hT1, hT2]
  have key : extend N.apply σ - extend Np.apply σ =
      extend N.apply (σ - Pm * σ * Pm) + (-1:ℂ) • extend Np.apply (σ - Pm * σ * Pm) := by
    rw [ThermOneQ.extend_sub, ThermOneQ.extend_sub, hex, neg_one_smul]
    abel
  rw [key]
  calc WildeQIT.traceNorm (extend N.apply (σ - Pm * σ * Pm) + (-1:ℂ) • extend Np.apply (σ - Pm * σ * Pm))
      ≤ WildeQIT.traceNorm (extend N.apply (σ - Pm * σ * Pm)) +
        WildeQIT.traceNorm ((-1:ℂ) • extend Np.apply (σ - Pm * σ * Pm)) := TK1 _ _
    _ = WildeQIT.traceNorm (extend N.apply (σ - Pm * σ * Pm)) +
        WildeQIT.traceNorm (extend Np.apply (σ - Pm * σ * Pm)) := by rw [TK2]; simp
    _ ≤ WildeQIT.traceNorm (σ - Pm * σ * Pm) + WildeQIT.traceNorm (σ - Pm * σ * Pm) :=
        add_le_add (TK6 N _).1 (TK6 Np _).1
    _ ≤ 2 * Real.sqrt δ + 2 * Real.sqrt δ := add_le_add hgent hgent
    _ = 4 * Real.sqrt δ := by ring
