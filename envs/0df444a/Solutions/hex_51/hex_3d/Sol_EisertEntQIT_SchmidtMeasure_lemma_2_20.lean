-- Prove2me | solution 1 for EisertEntQIT.SchmidtMeasure.lemma_2_20
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T16:14:23.348652+00:00
-- url     : https://prove2.me/submissions/60d2c102-27ea-463f-a6c5-7d6e020fe3e1

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts

open Matrix
open scoped ComplexOrder MatrixOrder

namespace EisertEntQIT.SchmidtMeasure

variable {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

omit [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] in
theorem normSq_smul_apply (c : ℂ) (ψ : Vec ι) (x : Config ι) :
    Complex.normSq ((c • ψ) x) = Complex.normSq c * Complex.normSq (ψ x) := by
  simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

theorem normSq_real_inv_sqrt_mul {r : ℝ} (hr : 0 < r) :
    Complex.normSq (((Real.sqrt r)⁻¹ : ℂ)) * r = 1 := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hr.le]
  simp [hr.ne']

theorem isUnitVec_scaled {r : ℝ} (hr : 0 < r) (ψ : Vec ι)
    (hψ : ∑ x, Complex.normSq (ψ x) = r) :
    IsUnitVec (((Real.sqrt r)⁻¹ : ℂ) • ψ) := by
  unfold IsUnitVec
  calc ∑ x, Complex.normSq ((((Real.sqrt r)⁻¹ : ℂ) • ψ) x)
      = ∑ x, Complex.normSq (((Real.sqrt r)⁻¹ : ℂ)) * Complex.normSq (ψ x) := by
        congr 1; ext x; exact normSq_smul_apply _ _ _
    _ = Complex.normSq (((Real.sqrt r)⁻¹ : ℂ)) * r := by rw [← Finset.mul_sum, hψ]
    _ = 1 := normSq_real_inv_sqrt_mul hr

theorem scaled_proj {r : ℝ} (hr : 0 < r) (ψ : Vec ι) :
    (r⁻¹ : ℂ) • proj ψ = proj (((Real.sqrt r)⁻¹ : ℂ) • ψ) := by
  have hrr : (r : ℂ)⁻¹ = ((Real.sqrt r)⁻¹ : ℂ) * ((Real.sqrt r)⁻¹ : ℂ) := by
    have h : (r : ℂ) = ((Real.sqrt r : ℂ)) * ((Real.sqrt r : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    rw [h, mul_inv]
  rw [hrr]
  ext x y
  simp [proj, vecMulVec, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, mul_assoc, mul_comm, mul_left_comm]

theorem schmidtMeasurePure_nonneg (ψ : Vec ι) : 0 ≤ schmidtMeasurePure ψ := by
  unfold schmidtMeasurePure
  by_cases h0 : tensorRank ψ = 0
  · rw [h0]; simp [Real.logb_zero]
  · have h1 : 1 ≤ tensorRank ψ := by omega
    have : (1 : ℝ) ≤ (tensorRank ψ : ℝ) := by exact_mod_cast h1
    exact Real.logb_nonneg (by norm_num) this

theorem tensorRank_zero_of_product (ψ : Vec ι) (hψ : IsProductVec ψ) (hψ0 : ψ ≠ 0) :
    tensorRank ψ = 1 := by
  obtain ⟨φ, rfl⟩ := hψ
  have hmem1 : HasProductDecomp (productVec φ) 1 := by
    refine ⟨fun _ => 1, fun _ => φ, ?_⟩
    simp [productVec]
  have hle1 : tensorRank (productVec φ) ≤ 1 := Nat.sInf_le hmem1
  have hne : (1 : ℕ) ≤ tensorRank (productVec φ) := by
    by_contra h
    push Not at h
    have h0 : tensorRank (productVec φ) = 0 := by omega
    have hmem : HasProductDecomp (productVec φ) 0 := by
      have hmem' := Nat.sInf_mem (s := {R : ℕ | HasProductDecomp (productVec φ) R}) ⟨1, hmem1⟩
      unfold tensorRank at h0
      rw [h0] at hmem'; exact hmem'
    obtain ⟨α, φ', hφ'⟩ := hmem
    simp at hφ'
    apply hψ0; rw [hφ']
  omega

theorem vec_ne_zero_of_unit (ψ : Vec ι) (hψ : IsUnitVec ψ) : ψ ≠ 0 := by
  intro h
  unfold IsUnitVec at hψ
  rw [h] at hψ
  simp at hψ

theorem productVec_ne_zero_of_unit (ψ : Vec ι) (hψ : IsUnitVec ψ) (hprod : IsProductVec ψ) :
    True := trivial

theorem schmidtMeasurePure_of_product (ψ : Vec ι) (hψ : IsUnitVec ψ) (hprod : IsProductVec ψ) :
    schmidtMeasurePure ψ = 0 := by
  unfold schmidtMeasurePure
  rw [tensorRank_zero_of_product ψ hprod (vec_ne_zero_of_unit ψ hψ)]
  simp

def valueSet (σ : Op ι) : Set ℝ :=
  {e : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι),
    IsPureDecomp σ p φ ∧ e = ∑ j, p j * schmidtMeasurePure (φ j)}

theorem schmidtMeasure_eq_sInf (σ : Op ι) : schmidtMeasure σ = sInf (valueSet σ) := rfl

theorem valueSet_nonneg (σ : Op ι) : ∀ e ∈ valueSet σ, 0 ≤ e := by
  rintro e ⟨m, p, φ, ⟨hp0, -, -, -⟩, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (schmidtMeasurePure_nonneg _)

theorem valueSet_bddBelow (σ : Op ι) : BddBelow (valueSet σ) :=
  ⟨0, fun e he => valueSet_nonneg σ e he⟩

theorem basisVec_unit (x0 : Config ι) : IsUnitVec (fun x => if x = x0 then (1:ℂ) else 0) := by
  unfold IsUnitVec
  simp [Finset.sum_eq_single x0]

theorem exists_pureDecomp_of_density (σ : Op ι) (hσ : IsDensity σ) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp σ p φ := by
  classical
  obtain ⟨hpsd, htr⟩ := hσ
  set B := CFC.sqrt σ with hBdef
  have hBself : IsSelfAdjoint B := (CFC.sqrt_nonneg σ).isSelfAdjoint
  have hBsq : B * B = σ := CFC.sqrt_mul_sqrt_self σ hpsd.nonneg
  have hBherm : Bᴴ = B := by
    have h := hBself.star_eq
    rw [star_eq_conjTranspose] at h
    exact h
  have hBapply : ∀ x y : Config ι, B y x = starRingEnd ℂ (B x y) := by
    intro x y
    have h := congrFun (congrFun hBherm x) y
    simp only [conjTranspose_apply] at h
    have h2 : starRingEnd ℂ (B y x) = B x y := h
    have h3 := congrArg (starRingEnd ℂ) h2
    simp at h3
    exact h3
  have hne : Nonempty (Config ι) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : σ.trace = 0 := by
      simp [Matrix.trace]
    rw [h0] at htr
    exact one_ne_zero htr.symm
  obtain ⟨x0⟩ := hne
  let e := Fintype.equivFin (Config ι)
  let m := Fintype.card (Config ι)
  let r : Fin m → ℝ := fun j => ∑ x, Complex.normSq (B x (e.symm j))
  let col : Fin m → Vec ι := fun j => fun x => B x (e.symm j)
  let φ : Fin m → Vec ι := fun j => if r j = 0 then (fun x => if x = x0 then (1:ℂ) else 0)
    else ((Real.sqrt (r j))⁻¹ : ℂ) • col j
  have hr_nonneg : ∀ j, 0 ≤ r j := fun j => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hsum_r : ∑ j, r j = 1 := by
    have htraceC : ((∑ y, ∑ x, Complex.normSq (B x y) : ℝ) : ℂ) = 1 := by
      have h1 : (σ.trace : ℂ) = 1 := by rw [htr]
      rw [← hBsq] at h1
      have hdiag : ∀ x, ((B * B) x x) = ((∑ y, Complex.normSq (B x y) : ℝ) : ℂ) := by
        intro x
        simp only [Matrix.mul_apply]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hBapply x y, Complex.normSq_eq_conj_mul_self]
        ring
      have h2 : (B * B).trace = ((∑ x, ∑ y, Complex.normSq (B x y) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hdiag x, Complex.ofReal_sum]
      rw [h2] at h1
      rw [Finset.sum_comm] at h1
      exact h1
    have h2 : ∑ j, r j = ∑ y, ∑ x, Complex.normSq (B x y) := by
      simp only [r]
      rw [Equiv.sum_comp e.symm (fun y => ∑ x, Complex.normSq (B x y))]
    rw [h2]
    exact_mod_cast htraceC
  refine ⟨m, r, φ, ?_, ?_, ?_, ?_⟩
  · intro j; exact hr_nonneg j
  · exact hsum_r
  · intro j
    by_cases hj : r j = 0
    · simp only [φ, hj, if_true]
      exact basisVec_unit x0
    · have hjpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hj)
      simp only [φ, hj, if_false]
      exact isUnitVec_scaled hjpos (col j) rfl
  · -- matrix equality
    have hterm : ∀ j, ((r j : ℂ) • proj (φ j)) = proj (col j) := by
      intro j
      by_cases hj : r j = 0
      · have hcol0 : col j = 0 := by
          funext x
          have hx : Complex.normSq (B x (e.symm j)) = 0 := by
            have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (B x (e.symm j)))).mp hj x (Finset.mem_univ x)
            exact h
          have : B x (e.symm j) = 0 := Complex.normSq_eq_zero.mp hx
          simp [col, this]
        simp [hj, hcol0, proj, vecMulVec]
        ext a b; simp
      · have hjpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hj)
        have hφj : φ j = ((Real.sqrt (r j))⁻¹ : ℂ) • col j := by simp [φ, hj]
        rw [hφj, ← scaled_proj hjpos (col j), smul_smul]
        have hc : ((r j : ℂ)) * ((r j : ℂ))⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hj)
        rw [hc, one_smul]
    have hsum_eq : σ = ∑ j, proj (col j) := by
      ext x x'
      have hσentry : σ x x' = ∑ y, B x y * starRingEnd ℂ (B x' y) := by
        have h := congrFun (congrFun hBsq x) x'
        simp only [Matrix.mul_apply] at h
        rw [← h]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hBapply x' y]
      rw [hσentry, Matrix.sum_apply]
      have hreindex : (∑ y, B x y * starRingEnd ℂ (B x' y)) = ∑ j, proj (col j) x x' := by
        have hcomp := Equiv.sum_comp e.symm (fun y => B x y * starRingEnd ℂ (B x' y))
        rw [← hcomp]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [proj, vecMulVec, Matrix.of_apply, Pi.star_apply, col]
        rw [starRingEnd_apply]
      exact hreindex
    rw [hsum_eq]
    exact Finset.sum_congr rfl fun j _ => (hterm j).symm

theorem trace_proj_unit (ψ : Vec ι) (hψ : IsUnitVec ψ) : (proj ψ).trace = 1 := by
  unfold proj
  rw [trace_vecMulVec]
  unfold IsUnitVec at hψ
  have h : ((∑ x, Complex.normSq (ψ x) : ℝ) : ℂ) = 1 := by exact_mod_cast hψ
  rw [Complex.ofReal_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [dotProduct, Pi.star_apply]
  show ψ x * star (ψ x) = _
  rw [show star (ψ x) = starRingEnd ℂ (ψ x) from rfl, mul_comm, Complex.normSq_eq_conj_mul_self]

theorem isDensity_proj (ψ : Vec ι) (hψ : IsUnitVec ψ) : IsDensity (proj ψ) := by
  refine ⟨?_, trace_proj_unit ψ hψ⟩
  unfold proj
  exact posSemidef_vecMulVec_self_star ψ

theorem schmidtMeasure_nonneg_of_density (σ : Op ι) (hσ : IsDensity σ) :
    0 ≤ schmidtMeasure σ := by
  obtain ⟨m, p, φ, hdec⟩ := exists_pureDecomp_of_density σ hσ
  have hmem : (∑ j, p j * schmidtMeasurePure (φ j)) ∈ valueSet σ := ⟨m, p, φ, hdec, rfl⟩
  have hne : (valueSet σ).Nonempty := ⟨_, hmem⟩
  unfold schmidtMeasure
  apply le_csInf hne
  intro e he
  exact valueSet_nonneg σ e he

theorem isDensity_of_pureDecomp (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) : IsDensity σ := by
  obtain ⟨hp0, hpsum, hunit, hσeq⟩ := hdec
  refine ⟨?_, ?_⟩
  · rw [hσeq]
    exact posSemidef_sum Finset.univ (fun j _ => by
      have h1 : ((p j : ℂ) • proj (φ j)).PosSemidef := by
        have hpsd : (proj (φ j)).PosSemidef := by
          unfold proj; exact posSemidef_vecMulVec_self_star _
        have := hpsd.smul (a := ((p j : ℝ) : ℂ)) (by
          rw [Complex.le_def]; simp [hp0 j]) 
        simpa using this
      exact h1)
  · rw [hσeq, trace_sum]
    simp only [trace_smul, smul_eq_mul]
    have ht : ∀ j, (proj (φ j)).trace = 1 := fun j => trace_proj_unit (φ j) (hunit j)
    simp [ht, ← Complex.ofReal_sum, hpsum]

theorem schmidtMeasure_of_fullySeparable (σ : Op ι) (hσ : IsFullySeparable σ) :
    schmidtMeasure σ = 0 := by
  obtain ⟨m, p, φ, hdec, hprod⟩ := hσ
  have hval : (∑ j, p j * schmidtMeasurePure (φ j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [schmidtMeasurePure_of_product (φ j) (hdec.2.2.1 j) (hprod j), mul_zero]
  have hmem : (0:ℝ) ∈ valueSet σ := ⟨m, p, φ, hdec, hval.symm⟩
  have hle : schmidtMeasure σ ≤ 0 := by
    unfold schmidtMeasure
    exact csInf_le (valueSet_bddBelow σ) hmem
  have hnn : 0 ≤ schmidtMeasure σ :=
    schmidtMeasure_nonneg_of_density σ (isDensity_of_pureDecomp σ p φ hdec)
  exact le_antisymm hle hnn


theorem valueSet_nonempty_of_density (σ : Op ι) (hσ : IsDensity σ) : (valueSet σ).Nonempty := by
  obtain ⟨m, p, φ, hdec⟩ := exists_pureDecomp_of_density σ hσ
  exact ⟨∑ j, p j * schmidtMeasurePure (φ j), m, p, φ, hdec, rfl⟩

theorem exists_near_optimal (σ : Op ι) (hσ : IsDensity σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp σ p φ ∧
      (∑ j, p j * schmidtMeasurePure (φ j)) < schmidtMeasure σ + ε := by
  have hne := valueSet_nonempty_of_density σ hσ
  have hlt : sInf (valueSet σ) < schmidtMeasure σ + ε := by
    have : schmidtMeasure σ = sInf (valueSet σ) := rfl
    rw [← this]; linarith
  obtain ⟨e, he, hlt_e⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨m, p, φ, hdec, rfl⟩ := he
  exact ⟨m, p, φ, hdec, hlt_e⟩

theorem schmidtMeasure_le_of_decomp (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) :
    schmidtMeasure σ ≤ ∑ j, p j * schmidtMeasurePure (φ j) := by
  unfold schmidtMeasure
  exact csInf_le (valueSet_bddBelow σ) ⟨m, p, φ, hdec, rfl⟩

theorem schmidtMeasure_convex {n : ℕ} (p : Fin n → ℝ) (σ : Fin n → Op ι)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hσdens : ∀ i, IsDensity (σ i)) :
    schmidtMeasure (∑ i, ((p i : ℂ)) • σ i) ≤ ∑ i, p i * schmidtMeasure (σ i) := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  have hex : ∀ i, ∃ (m : ℕ) (p' : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp (σ i) p' φ ∧
      (∑ j, p' j * schmidtMeasurePure (φ j)) < schmidtMeasure (σ i) + ε := fun i =>
    exists_near_optimal (σ i) (hσdens i) hε
  choose mm pp φφ hdec hnear using hex
  let M := ∑ i, mm i
  let e := finSigmaFinEquiv (n := mm)
  let P : Fin M → ℝ := fun a => p (e.symm a).1 * pp (e.symm a).1 (e.symm a).2
  let Φ : Fin M → Vec ι := fun a => φφ (e.symm a).1 (e.symm a).2
  have hP0 : ∀ a, 0 ≤ P a := fun a => mul_nonneg (hp0 _) ((hdec _).1 _)
  have hPsum : ∑ a, P a = 1 := by
    have h1 : ∑ a, P a = ∑ a : Sigma (fun i : Fin n => Fin (mm i)), p a.1 * pp a.1 a.2 := by
      have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => p a.1 * pp a.1 a.2)
      exact h
    rw [h1, Fintype.sum_sigma' (fun i j => p i * pp i j)]
    calc (∑ i, ∑ j, p i * pp i j) = ∑ i, p i * (∑ j, pp i j) := by
          congr 1; ext i; rw [Finset.mul_sum]
      _ = ∑ i, p i * 1 := by congr 1; ext i; rw [(hdec i).2.1]
      _ = 1 := by simpa using hpsum
  have hΦunit : ∀ a, IsUnitVec (Φ a) := fun a => (hdec _).2.2.1 _
  have hdecomp : IsPureDecomp (∑ i, ((p i : ℂ)) • σ i) P Φ := by
    refine ⟨hP0, hPsum, hΦunit, ?_⟩
    have hσeq : ∀ i, σ i = ∑ j, ((pp i j : ℂ)) • proj (φφ i j) := fun i => (hdec i).2.2.2
    -- LHS expand
    have hexpand : (∑ i, ((p i : ℂ)) • σ i) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hσeq i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      push_cast; ring
    have hRHS : (∑ a, ((P a : ℂ)) • proj (Φ a)) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      have h1 : (∑ a, ((P a : ℂ)) • proj (Φ a)) =
          ∑ a : Sigma (fun i : Fin n => Fin (mm i)), ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2) := by
        have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2))
        exact h
      rw [h1, Fintype.sum_sigma' (fun i j => ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j))]
    rw [hexpand, hRHS]
  have hle := schmidtMeasure_le_of_decomp _ P Φ hdecomp
  have hval : (∑ a, P a * schmidtMeasurePure (Φ a)) =
      ∑ i, p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j)) := by
    have h1 : (∑ a, P a * schmidtMeasurePure (Φ a)) =
        ∑ a : Sigma (fun i : Fin n => Fin (mm i)), (p a.1 * pp a.1 a.2) * schmidtMeasurePure (φφ a.1 a.2) := by
      have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => (p a.1 * pp a.1 a.2) * schmidtMeasurePure (φφ a.1 a.2))
      exact h
    rw [h1, Fintype.sum_sigma' (fun i j => (p i * pp i j) * schmidtMeasurePure (φφ i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hval] at hle
  refine hle.trans ?_
  have hbound : ∀ i, p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j)) ≤
      p i * schmidtMeasure (σ i) + p i * ε := by
    intro i
    have := mul_le_mul_of_nonneg_left (hnear i).le (hp0 i)
    calc p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j))
        ≤ p i * (schmidtMeasure (σ i) + ε) := this
      _ = p i * schmidtMeasure (σ i) + p i * ε := by ring
  calc (∑ i, p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j)))
      ≤ ∑ i, (p i * schmidtMeasure (σ i) + p i * ε) := Finset.sum_le_sum fun i _ => hbound i
    _ = (∑ i, p i * schmidtMeasure (σ i)) + ε := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]

theorem fiber_sum_local (k : Fin N) (x : Config ι) (g : ι k → ℂ) :
    (∑ i : Config ι, if ∀ l, l ≠ k → x l = i l then g (i k) else 0) = ∑ z : ι k, g z := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ (α := Config ι)) (t := Finset.univ (α := ι k))
    (g := fun i : Config ι => i k) (fun i _ => Finset.mem_univ (i k))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have huniq : Finset.univ.filter (fun i : Config ι => i k = z ∧ ∀ l, l ≠ k → x l = i l) =
      {Function.update x k z} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hik, hi⟩
      funext l
      by_cases hl : l = k
      · subst hl; simp [hik]
      · rw [Function.update_of_ne hl, hi l hl]
    · intro hi
      subst hi
      constructor
      · simp
      · intro l hl; simp [Function.update_of_ne hl]
  rw [← Finset.sum_filter]
  rw [show (Finset.univ.filter (fun i : Config ι => i k = z)).filter (fun i => ∀ l, l ≠ k → x l = i l)
      = Finset.univ.filter (fun i : Config ι => i k = z ∧ ∀ l, l ≠ k → x l = i l) from by ext i; simp]
  rw [huniq]
  simp

theorem localOp_mulVec_productVec (k : Fin N) (A : Matrix (ι k) (ι k) ℂ)
    (φ : (l : Fin N) → ι l → ℂ) :
    localOp k A *ᵥ productVec φ =
      productVec (Function.update φ k (fun y => ∑ z, A y z * φ k z)) := by
  classical
  funext x
  have hrhs : productVec (Function.update φ k (fun y => ∑ z, A y z * φ k z)) x =
      (∑ z, A (x k) z * φ k z) * ∏ l ∈ Finset.univ.erase k, φ l (x l) := by
    unfold productVec
    have h1 : (∏ l, Function.update φ k (fun y => ∑ z, A y z * φ k z) l (x l)) =
        (Function.update φ k (fun y => ∑ z, A y z * φ k z) k (x k)) *
          ∏ l ∈ Finset.univ.erase k, Function.update φ k (fun y => ∑ z, A y z * φ k z) l (x l) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [h1]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [Finset.mem_erase] at hl
      simp [Function.update_of_ne hl.1]
  rw [hrhs]
  simp only [mulVec, dotProduct, localOp, productVec]
  have hterm : ∀ i : Config ι,
      (if ∀ l, l ≠ k → x l = i l then A (x k) (i k) else 0) * ∏ l, φ l (i l) =
      (∏ l ∈ Finset.univ.erase k, φ l (x l)) *
        (if ∀ l, l ≠ k → x l = i l then A (x k) (i k) * φ k (i k) else 0) := by
    intro i
    by_cases hi : ∀ l, l ≠ k → x l = i l
    · rw [if_pos hi, if_pos hi]
      have h1 := (Finset.mul_prod_erase Finset.univ (fun l => φ l (i l)) (Finset.mem_univ k)).symm
      rw [h1]
      have hprod : (∏ l ∈ Finset.univ.erase k, φ l (i l)) = ∏ l ∈ Finset.univ.erase k, φ l (x l) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [Finset.mem_erase] at hl
        rw [hi l hl.1]
      rw [hprod]; ring
    · rw [if_neg hi, if_neg hi, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, fiber_sum_local k x (fun z => A (x k) z * φ k z)]
  rw [mul_comm]

theorem hasProductDecomp_card (ψ : Vec ι) : HasProductDecomp ψ (Fintype.card (Config ι)) := by
  classical
  let e := Fintype.equivFin (Config ι)
  refine ⟨fun j => ψ (e.symm j), fun j l y => if y = (e.symm j) l then 1 else 0, ?_⟩
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec]
  have hcomp : (∑ j : Fin (Fintype.card (Config ι)), ψ (e.symm j) * ∏ l, (if x l = (e.symm j) l then (1:ℂ) else 0))
      = ∑ y : Config ι, ψ y * ∏ l, (if x l = y l then (1:ℂ) else 0) := by
    exact Equiv.sum_comp e.symm (fun y : Config ι => ψ y * ∏ l, (if x l = y l then (1:ℂ) else 0))
  rw [hcomp]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hex : ∃ l, x l ≠ y l := by
      by_contra h
      push Not at h
      exact hyx (funext fun l => (h l).symm)
    obtain ⟨l, hl⟩ := hex
    have hz : (if x l = y l then (1:ℂ) else 0) = 0 := by simp [hl]
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hz, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem tensorRank_le_of_localOp (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    tensorRank (localOp k A *ᵥ ψ) ≤ tensorRank ψ := by
  classical
  have hmem : HasProductDecomp ψ (tensorRank ψ) := by
    have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card ψ⟩
    have h := Nat.sInf_mem hne
    exact h
  obtain ⟨α, φ, hφ⟩ := hmem
  have hmem2 : HasProductDecomp (localOp k A *ᵥ ψ) (tensorRank ψ) := by
    refine ⟨α, fun i => Function.update (φ i) k (fun y => ∑ z, A y z * (φ i) k z), ?_⟩
    conv_lhs => rw [hφ]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, localOp_mulVec_productVec]
  exact Nat.sInf_le hmem2

theorem schmidtMeasurePure_le_of_localOp (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    schmidtMeasurePure (localOp k A *ᵥ ψ) ≤ schmidtMeasurePure ψ := by
  unfold schmidtMeasurePure
  have hle := tensorRank_le_of_localOp k A ψ
  by_cases hz : tensorRank (localOp k A *ᵥ ψ) = 0
  · rw [hz]
    simp only [Nat.cast_zero, Real.logb_zero]
    by_cases h0 : tensorRank ψ = 0
    · rw [h0]; simp
    · have h1 : (1:ℝ) ≤ (tensorRank ψ : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank ψ)
      exact Real.logb_nonneg (by norm_num) h1
  · have hpos : (0:ℝ) < (tensorRank (localOp k A *ᵥ ψ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ tensorRank (localOp k A *ᵥ ψ))
    exact Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hle)

theorem localOp_add (k : Fin N) (A B : Matrix (ι k) (ι k) ℂ) :
    localOp k (A + B) = localOp k A + localOp k B := by
  classical
  ext x y
  simp only [localOp, Matrix.add_apply]
  split_ifs <;> simp_all

theorem localOp_conjTranspose (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) :
    (localOp k A)ᴴ = localOp k Aᴴ := by
  classical
  ext x y
  simp only [localOp, conjTranspose_apply]
  by_cases h : ∀ l, l ≠ k → y l = x l
  · have h' : ∀ l, l ≠ k → x l = y l := fun l hl => (h l hl).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ l, l ≠ k → x l = y l := fun hh => h (fun l hl => (hh l hl).symm)
    simp [h, h']

theorem localOp_one (k : Fin N) : localOp k (1 : Matrix (ι k) (ι k) ℂ) = 1 := by
  classical
  ext x y
  simp only [localOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hlk : x k = y k
    · have hne : ¬ ∀ l, l ≠ k → x l = y l := by
        intro hh; apply hxy; funext l
        by_cases hl : l = k
        · subst hl; exact hlk
        · exact hh l hl
      simp [hne, hxy]
    · simp [hlk, hxy]

theorem localOp_mul (k : Fin N) (A B : Matrix (ι k) (ι k) ℂ) :
    localOp k (A * B) = localOp k A * localOp k B := by
  classical
  ext x y
  simp only [localOp, Matrix.mul_apply]
  by_cases hxy : ∀ l, l ≠ k → x l = y l
  · rw [if_pos hxy]
    -- RHS: sum over intermediate configs; fiber over z = (intermediate) k with off-k = x off-k (= y off-k)
    rw [← fiber_sum_local k x (fun z => A (x k) z * B z (y k))]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi1 : ∀ l, l ≠ k → x l = i l
    · rw [if_pos hi1]
      have hi2 : ∀ l, l ≠ k → i l = y l := fun l hl => by rw [← hi1 l hl, hxy l hl]
      rw [if_pos hi2, if_pos hi1]
    · simp [hi1]
  · rw [if_neg hxy]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi1 : ∀ l, l ≠ k → x l = i l
    · rw [if_pos hi1]
      have hi2 : ¬ ∀ l, l ≠ k → i l = y l := by
        intro hh; apply hxy; intro l hl; rw [hi1 l hl, hh l hl]
      rw [if_neg hi2, mul_zero]
    · rw [if_neg hi1, zero_mul]

theorem localOp_sum {m : Type*} [Fintype m] (k : Fin N) (A : m → Matrix (ι k) (ι k) ℂ) :
    localOp k (∑ i, A i) = ∑ i, localOp k (A i) := by
  classical
  ext x y
  simp only [localOp, Matrix.mul_apply, Matrix.sum_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  · simp [h]

theorem proj_localOp_mulVec (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    localOp k A * proj ψ * (localOp k A)ᴴ = proj (localOp k A *ᵥ ψ) := by
  unfold proj
  rw [mul_vecMulVec, vecMulVec_mul, (star_mulVec (localOp k A) ψ).symm]

theorem conjTranspose_localOp_mul (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) :
    (localOp k A)ᴴ * localOp k A = localOp k (Aᴴ * A) := by
  rw [localOp_conjTranspose, ← localOp_mul]

theorem localOp_conjTranspose_mul_self_sum_eq_one (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A) :
    (∑ i, ∑ j, (localOp k (A i j))ᴴ * localOp k (A i j)) = 1 := by
  have h1 : ∀ i j, (localOp k (A i j))ᴴ * localOp k (A i j) = localOp k ((A i j)ᴴ * A i j) :=
    fun i j => conjTranspose_localOp_mul k (A i j)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))]
  have h2 : (∑ i, ∑ j, localOp k ((A i j)ᴴ * A i j)) = localOp k (∑ i, ∑ j, (A i j)ᴴ * A i j) := by
    rw [localOp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localOp_sum]
  rw [h2, hA, localOp_one]

theorem trace_localOp_conj_mul_proj (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    (localOp k A * proj ψ * (localOp k A)ᴴ).trace.re =
      ∑ x, Complex.normSq ((localOp k A *ᵥ ψ) x) := by
  rw [proj_localOp_mulVec]
  have hC : (proj (localOp k A *ᵥ ψ)).trace =
      ((∑ x, Complex.normSq ((localOp k A *ᵥ ψ) x) : ℝ) : ℂ) := by
    unfold proj
    rw [trace_vecMulVec, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dotProduct, Pi.star_apply]
    show (localOp k A *ᵥ ψ) x * star ((localOp k A *ᵥ ψ) x) = _
    rw [show star ((localOp k A *ᵥ ψ) x) = starRingEnd ℂ ((localOp k A *ᵥ ψ) x) from rfl, mul_comm, Complex.normSq_eq_conj_mul_self]
  rw [hC, Complex.ofReal_re]

theorem re_sum_complex {ι' : Type*} [Fintype ι'] (f : ι' → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := map_sum Complex.reAddGroupHom f Finset.univ

theorem trace_sum_localOp_proj (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    (∑ i, ∑ j, localOp k (A i j) * proj ψ * (localOp k (A i j))ᴴ).trace.re =
      ∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) := by
  rw [trace_sum, re_sum_complex]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_sum, re_sum_complex]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact trace_localOp_conj_mul_proj k (A i j) ψ


theorem sum_normSq_localOp_eq_one (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A)
    (ψ : Vec ι) (hψ : IsUnitVec ψ) :
    (∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x)) = 1 := by
  have hcomp := localOp_conjTranspose_mul_self_sum_eq_one k A hA
  have htrC : ∀ i j, ((localOp k (A i j))ᴴ * localOp k (A i j) * proj ψ).trace =
      ((∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) := by
    intro i j
    have hcyc : ((localOp k (A i j))ᴴ * localOp k (A i j) * proj ψ).trace =
        (localOp k (A i j) * proj ψ * (localOp k (A i j))ᴴ).trace := by
      have h1 : ((localOp k (A i j))ᴴ * localOp k (A i j) * proj ψ).trace =
          (proj ψ * (localOp k (A i j))ᴴ * localOp k (A i j)).trace :=
        trace_mul_cycle _ _ _
      have h2 : (proj ψ * (localOp k (A i j))ᴴ * localOp k (A i j)).trace =
          (localOp k (A i j) * proj ψ * (localOp k (A i j))ᴴ).trace := by
        rw [trace_mul_cycle (proj ψ) ((localOp k (A i j))ᴴ) (localOp k (A i j))]
      rw [h1, h2]
    rw [hcyc]
    have hC : (proj (localOp k (A i j) *ᵥ ψ)).trace =
        ((∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) := by
      unfold proj
      rw [trace_vecMulVec, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [dotProduct, Pi.star_apply]
      show (localOp k (A i j) *ᵥ ψ) x * star ((localOp k (A i j) *ᵥ ψ) x) = _
      rw [show star ((localOp k (A i j) *ᵥ ψ) x) = starRingEnd ℂ ((localOp k (A i j) *ᵥ ψ) x) from rfl, mul_comm, Complex.normSq_eq_conj_mul_self]
    rw [← proj_localOp_mulVec] at *
    exact hC
  have hsumC : ((∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) = 1 := by
    have h1 : ((∑ i, ∑ j, (localOp k (A i j))ᴴ * localOp k (A i j)) * proj ψ).trace = 1 := by
      rw [hcomp, Matrix.one_mul]
      exact trace_proj_unit ψ hψ
    rw [Finset.sum_mul] at h1
    rw [trace_sum] at h1
    simp_rw [Finset.sum_mul, trace_sum, htrC] at h1
    have hcast : ((∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) =
        ∑ i, ∑ j, ((∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast]
    exact h1
  exact_mod_cast hsumC

theorem outcomeProb_eq (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) (i : Fin K) :
    outcomeProb k A σ i = ∑ jj, p jj * (∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)) := by
  unfold outcomeProb
  obtain ⟨hp0, hpsum, hunit, hσeq⟩ := hdec
  rw [hσeq]
  have hterm : ∀ j : Fin J, ∀ jj : Fin m,
      localOp k (A i j) * (((p jj : ℂ)) • proj (φ jj)) * (localOp k (A i j))ᴴ =
        ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ) := by
    intro j jj
    rw [Matrix.mul_smul, smul_mul]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  -- goal: (∑ j, ∑ jj, ...) trace .re ; push into sum
  rw [trace_sum, re_sum_complex]
  refine Finset.sum_congr rfl fun jj _ => ?_
  rw [trace_sum, re_sum_complex]
  -- per (jj,j): trace(p • ...) .re = p * normSqSum
  have hper : ∀ j : Fin J,
      (localOp k (A i j) * (((p jj : ℂ)) • proj (φ jj)) * (localOp k (A i j))ᴴ).trace.re =
        p jj * (∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)) := by
    intro j
    rw [hterm j jj, trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hre : (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ).trace.re =
        ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x) := trace_localOp_conj_mul_proj k (A i j) (φ jj)
    rw [hre]; ring
  rw [Finset.sum_congr rfl (fun j _ => hper j), ← Finset.mul_sum]

theorem outcomeProb_nonneg_of_decomp (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) (i : Fin K) :
    0 ≤ outcomeProb k A σ i := by
  rw [outcomeProb_eq k A σ p φ hdec i]
  refine Finset.sum_nonneg fun jj _ => mul_nonneg (hdec.1 jj) ?_
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _

theorem postState_eq (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) (i : Fin K) :
    postState k A σ i =
      ((outcomeProb k A σ i : ℂ)⁻¹) • ∑ j, ∑ jj, ((p jj : ℂ)) •
        (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ) := by
  unfold postState
  obtain ⟨hp0, hpsum, hunit, hσeq⟩ := hdec
  rw [hσeq]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun jj _ => ?_
  rw [Matrix.mul_smul, smul_mul]



theorem exists_unitVec (σ : Op ι) (hσ : IsDensity σ) : ∃ ψ : Vec ι, IsUnitVec ψ := by
  classical
  have hne : Nonempty (Config ι) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨hpsd, htr⟩ := hσ
    have h0 : σ.trace = 0 := by simp [Matrix.trace]
    rw [h0] at htr; exact one_ne_zero htr.symm
  obtain ⟨x0⟩ := hne
  exact ⟨fun x => if x = x0 then 1 else 0, basisVec_unit x0⟩


theorem tensorRank_smul (c : ℂ) (hc : c ≠ 0) (ψ : Vec ι) :
    tensorRank (c • ψ) = tensorRank ψ := by
  classical
  have hmem : HasProductDecomp ψ (tensorRank ψ) := by
    have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card ψ⟩
    exact Nat.sInf_mem hne
  have hmem2 : HasProductDecomp (c • ψ) (tensorRank ψ) := by
    obtain ⟨α, φ, hφ⟩ := hmem
    refine ⟨fun i => c * α i, φ, ?_⟩
    conv_lhs => rw [hφ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have hmem3 : HasProductDecomp ψ (tensorRank (c • ψ)) := by
    have hne : ({R : ℕ | HasProductDecomp (c • ψ) R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card (c • ψ)⟩
    have h := Nat.sInf_mem hne
    obtain ⟨α, φ, hφ⟩ := h
    refine ⟨fun i => c⁻¹ * α i, φ, ?_⟩
    have hψeq : ψ = c⁻¹ • (c • ψ) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    conv_lhs => rw [hψeq, hφ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  exact le_antisymm (Nat.sInf_le hmem2) (Nat.sInf_le hmem3)

theorem schmidtMeasurePure_smul (c : ℂ) (hc : c ≠ 0) (ψ : Vec ι) :
    schmidtMeasurePure (c • ψ) = schmidtMeasurePure ψ := by
  unfold schmidtMeasurePure
  rw [tensorRank_smul c hc ψ]

theorem schmidtMeasure_measurement_of_decomp (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A)
    (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι) (hdec : IsPureDecomp σ p φ) :
    (∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i)) ≤
      ∑ jj, p jj * schmidtMeasurePure (φ jj) := by
  classical
  -- notation r i j jj and s i jj
  set r : Fin K → Fin J → Fin m → ℝ := fun i j jj =>
    ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x) with hrdef
  set s : Fin K → Fin m → ℝ := fun i jj => ∑ j, r i j jj with hsdef
  have hr0 : ∀ i j jj, 0 ≤ r i j jj := fun i j jj =>
    Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hs0 : ∀ i jj, 0 ≤ s i jj := fun i jj => Finset.sum_nonneg fun j _ => hr0 i j jj
  have hcomp_jj : ∀ jj, (∑ i, s i jj) = 1 := by
    intro jj
    have h := sum_normSq_localOp_eq_one k A hA (φ jj) (hdec.2.2.1 jj)
    -- h : ∑ i, ∑ j, ∑ x, normSq = 1 ; s i jj = ∑ j, r i j jj = ∑ j, ∑ x ...
    calc (∑ i, s i jj) = ∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x) := rfl
      _ = 1 := h
  have hp_i : ∀ i, outcomeProb k A σ i = ∑ jj, p jj * s i jj := by
    intro i
    rw [outcomeProb_eq k A σ p φ hdec i]
  have hp_nonneg_i : ∀ i, 0 ≤ outcomeProb k A σ i := fun i =>
    outcomeProb_nonneg_of_decomp k A σ p φ hdec i
  -- per i bound
  have hper : ∀ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i) ≤
      ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) := by
    intro i
    by_cases hpi : outcomeProb k A σ i = 0
    · rw [hpi, zero_mul]
      refine Finset.sum_nonneg fun jj _ => ?_
      exact mul_nonneg (mul_nonneg (hdec.1 jj) (hs0 i jj)) (schmidtMeasurePure_nonneg _)
    · -- build pure decomp of postState with index Sigma (Fin J × Fin m) encoded Fin
      have hpi_pos : outcomeProb k A σ i ≠ 0 := hpi
      -- postState expression via postState_eq
      have hpost := postState_eq k A σ p φ hdec i
      -- weights on Sigma type
      let idx := Sigma (fun j : Fin J => Fin m)
      -- encode: use Fin (J*m) via equiv? Use finProdFinEquiv : Fin J × Fin m ≃ Fin (J*m)
      let e2 := finProdFinEquiv (m := J) (n := m)
      let M2 := J * m
      let P2 : Fin M2 → ℝ := fun a =>
        let jj := (e2.symm a).2
        let j := (e2.symm a).1
        (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj)
      obtain ⟨ψ0, hψ0⟩ := exists_unitVec σ (isDensity_of_pureDecomp σ p φ hdec)
      let Φ2 : Fin M2 → Vec ι := fun a =>
        let jj := (e2.symm a).2
        let j := (e2.symm a).1
        if r i j jj = 0 then ψ0
        else ((Real.sqrt (r i j jj))⁻¹ : ℂ) • (localOp k (A i j) *ᵥ φ jj)
      -- P2 weights sum to 1
      have hP2_nonneg : ∀ a, 0 ≤ P2 a := by
        intro a
        simp only [P2]
        exact mul_nonneg (inv_nonneg.mpr (hp_nonneg_i i)) (mul_nonneg (hdec.1 _) (hr0 i _ _))
      have hP2_sum : ∑ a, P2 a = 1 := by
        have h1 : (∑ a, P2 a) = ∑ a : Fin J × Fin m,
            (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) := by
          exact Equiv.sum_comp e2.symm (fun a : Fin J × Fin m => (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2))
        rw [h1, Fintype.sum_prod_type]
        -- ∑ j, ∑ jj, pi⁻¹ * (p jj * r i j jj) = pi⁻¹ * ∑ jj p jj * s i jj = pi⁻¹ * pi = 1
        have h2 : (∑ j, ∑ jj, (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj)) =
            (outcomeProb k A σ i)⁻¹ * (∑ jj, p jj * s i jj) := by
          have step1 : (∑ j, ∑ jj, (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj)) =
              ∑ jj, ∑ j, (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj) :=
            Finset.sum_comm
          rw [step1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun jj _ => ?_
          have hsjj : s i jj = ∑ j, r i j jj := rfl
          rw [hsjj, Finset.mul_sum, Finset.mul_sum]
        rw [h2, ← hp_i i, inv_mul_cancel₀ hpi_pos]
      have hΦ2_unit : ∀ a, IsUnitVec (Φ2 a) := by
        intro a
        by_cases ha : r i (e2.symm a).1 (e2.symm a).2 = 0
        · simp only [Φ2, ha, if_true]; exact hψ0
        · have hpos : 0 < r i (e2.symm a).1 (e2.symm a).2 :=
            lt_of_le_of_ne (hr0 i _ _) (Ne.symm ha)
          simp only [Φ2, ha, if_false]
          exact isUnitVec_scaled hpos _ rfl
      have hterm2 : ∀ a, ((P2 a : ℂ)) • proj (Φ2 a) =
          ((outcomeProb k A σ i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
            proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)) := by
        intro a
        by_cases ha : r i (e2.symm a).1 (e2.symm a).2 = 0
        · have hr0' : r i (e2.symm a).1 (e2.symm a).2 = 0 := ha
          have hP20 : P2 a = 0 := by simp [P2, hr0']
          have hloc0 : localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2 = 0 := by
            funext x
            have hx : Complex.normSq ((localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x) = 0 := by
              have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg ((localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x))).mp hr0' x (Finset.mem_univ x)
              exact h
            have : (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x = 0 := Complex.normSq_eq_zero.mp hx
            simpa using this
          simp [hP20, hloc0, proj, vecMulVec]
          ext a b; simp
        · have hpos : 0 < r i (e2.symm a).1 (e2.symm a).2 :=
            lt_of_le_of_ne (hr0 i _ _) (Ne.symm ha)
          have hΦ : Φ2 a = ((Real.sqrt (r i (e2.symm a).1 (e2.symm a).2))⁻¹ : ℂ) •
              (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) := by simp [Φ2, ha]
          rw [hΦ]
          have hsc := scaled_proj hpos (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)
          -- P2 a = pi⁻¹ * (p * r); cast: ((P2 a:ℝ):ℂ) = pi⁻¹ * (p:ℂ) * (r:ℂ)
          have hcast : ((P2 a : ℝ) : ℂ) = ((outcomeProb k A σ i : ℂ)⁻¹) * ((p (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℝ) : ℂ) := by
            simp [P2]
            push_cast
            ring
          rw [hcast, ← scaled_proj hpos (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)]
          rw [smul_smul, smul_smul]
          have hrC : ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) ≠ 0 := by exact_mod_cast ha
          have hcoeff : ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
              ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹ =
              ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) := by
            have hrr : ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹ = 1 :=
              mul_inv_cancel₀ hrC
            calc ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
                ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹
                = ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
                    (((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹) := by ring
              _ = ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) * 1 := by rw [hrr]
              _ = ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) := by ring
          -- goal coeff form may differ in grouping; convert via smul_smul normal form both sides already combined?
          rw [hcoeff]
      have hpost_decomp : IsPureDecomp (postState k A σ i) P2 Φ2 := by
        refine ⟨hP2_nonneg, hP2_sum, hΦ2_unit, ?_⟩
        rw [hpost]
        rw [Finset.sum_congr rfl (fun a _ => hterm2 a)]
        have hL : ∀ j jj, localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ =
            proj (localOp k (A i j) *ᵥ φ jj) := fun j jj => proj_localOp_mulVec k (A i j) (φ jj)
        have hLsum : (∑ j, ∑ jj, ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ)) =
            ∑ j, ∑ jj, ((p jj : ℂ)) • proj (localOp k (A i j) *ᵥ φ jj) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun jj _ => by rw [hL j jj]
        have hcomp2 : (∑ a, ((outcomeProb k A σ i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
            proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2))) =
            ∑ a : Fin J × Fin m, ((outcomeProb k A σ i : ℂ)⁻¹) • (((p a.2 : ℂ)) •
            proj (localOp k (A i a.1) *ᵥ φ a.2)) :=
          Equiv.sum_comp e2.symm (fun a : Fin J × Fin m => ((outcomeProb k A σ i : ℂ)⁻¹) • (((p a.2 : ℂ)) • proj (localOp k (A i a.1) *ᵥ φ a.2)))
        calc ((outcomeProb k A σ i : ℂ)⁻¹) • (∑ j, ∑ jj, ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ))
            = ((outcomeProb k A σ i : ℂ)⁻¹) • (∑ j, ∑ jj, ((p jj : ℂ)) • proj (localOp k (A i j) *ᵥ φ jj)) := by rw [hLsum]
          _ = ∑ a, ((outcomeProb k A σ i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
                proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)) := by
              rw [hcomp2, Fintype.sum_prod_type]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.smul_sum]
      have hle2 := schmidtMeasure_le_of_decomp (postState k A σ i) P2 Φ2 hpost_decomp
      have hval2 : outcomeProb k A σ i * (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) ≤
          ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) := by
        have hsumval : (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) =
            ∑ a : Fin J × Fin m, (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) *
              schmidtMeasurePure (if r i a.1 a.2 = 0 then ψ0 else ((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2)) := by
          have h := Equiv.sum_comp e2.symm (fun a : Fin J × Fin m => (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) *
              schmidtMeasurePure (if r i a.1 a.2 = 0 then ψ0 else ((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2)))
          simpa [P2, Φ2] using h
        have hterm_le : ∀ a : Fin J × Fin m,
            (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) *
              schmidtMeasurePure (if r i a.1 a.2 = 0 then ψ0 else ((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2))
            ≤ (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2) := by
          intro a
          by_cases har : r i a.1 a.2 = 0
          · simp [har]
          · rw [if_neg har]
            have hnonneg_coeff : 0 ≤ (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) :=
              mul_nonneg (inv_nonneg.mpr (hp_nonneg_i i)) (mul_nonneg (hdec.1 _) (hr0 i _ _))
            refine mul_le_mul_of_nonneg_left ?_ hnonneg_coeff
            have hle_loc := schmidtMeasurePure_le_of_localOp k (A i a.1) (φ a.2)
            have heq_scaled : schmidtMeasurePure (((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2)) =
                schmidtMeasurePure (localOp k (A i a.1) *ᵥ φ a.2) := by
              have hc : (((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ)) ≠ 0 := by
                have hpos : 0 < r i a.1 a.2 := lt_of_le_of_ne (hr0 i _ _) (Ne.symm har)
                have hsqrt : Real.sqrt (r i a.1 a.2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
                simp [hsqrt]
              exact schmidtMeasurePure_smul _ hc _
            rw [heq_scaled]
            exact hle_loc
        have hpos_i : (0:ℝ) ≤ outcomeProb k A σ i := hp_nonneg_i i
        have hmul_le : outcomeProb k A σ i * (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) ≤
            outcomeProb k A σ i * (∑ a : Fin J × Fin m, (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2)) := by
          rw [hsumval]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm_le a) hpos_i
        refine hmul_le.trans ?_
        have hcancel : outcomeProb k A σ i * (∑ a : Fin J × Fin m, (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2)) =
            ∑ a : Fin J × Fin m, (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hpiC : outcomeProb k A σ i ≠ 0 := hpi_pos
          field_simp
        rw [hcancel, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun jj _ => ?_
        have hsjj : s i jj = ∑ j, r i j jj := rfl
        have h1 : (∑ j, (p jj * r i j jj) * schmidtMeasurePure (φ jj)) =
            p jj * s i jj * schmidtMeasurePure (φ jj) := by
          rw [hsjj, Finset.mul_sum, Finset.sum_mul]
        rw [h1]
      calc outcomeProb k A σ i * schmidtMeasure (postState k A σ i)
          ≤ outcomeProb k A σ i * (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) :=
            mul_le_mul_of_nonneg_left hle2 (hp_nonneg_i i)
        _ ≤ ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) := hval2
  calc (∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i))
      ≤ ∑ i, ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = ∑ jj, p jj * schmidtMeasurePure (φ jj) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jj _ => ?_
        have h1 : (∑ i, p jj * s i jj * schmidtMeasurePure (φ jj)) =
            (p jj * schmidtMeasurePure (φ jj)) * (∑ i, s i jj) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [h1, hcomp_jj jj, mul_one]

theorem schmidtMeasure_measurement (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A)
    (σ : Op ι) (hσ : IsDensity σ) :
    (∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i)) ≤ schmidtMeasure σ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, p, φ, hdec, hnear⟩ := exists_near_optimal σ hσ hε
  exact (schmidtMeasure_measurement_of_decomp k A hA σ p φ hdec).trans hnear.le


theorem proposition_2_17_proved {N : ℕ} (ι : Fin N → Type*) [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] :
    IsEntanglementMonotone (schmidtMeasure (ι := ι)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (by exact ⟨fun σ hσ => schmidtMeasure_nonneg_of_density σ hσ,
    fun σ hσ => schmidtMeasure_of_fullySeparable σ hσ,
    fun n p σ hp0 hpsum hσdens => schmidtMeasure_convex p σ hp0 hpsum hσdens,
    fun k K J A hA σ hσ => schmidtMeasure_measurement k A hA σ hσ⟩ :
    (∀ σ : Op ι, IsDensity σ → 0 ≤ schmidtMeasure σ) ∧
    (∀ σ : Op ι, IsFullySeparable σ → schmidtMeasure σ = 0) ∧
    (∀ (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Op ι), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        (∀ i, IsDensity (σ i)) → schmidtMeasure (∑ i, (p i : ℂ) • σ i) ≤ ∑ i, p i * schmidtMeasure (σ i)) ∧
    (∀ (k : Fin N) (K J : ℕ) (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ),
        IsLocalMeasurement A → ∀ σ : Op ι, IsDensity σ →
          ∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i) ≤ schmidtMeasure σ))
  exact ⟨h1, h2, h3, h4⟩


/-- Combined vector for systems held by same parties: party k holds (ι k × ι' k). -/
def combineVec {ι ι' : Fin N → Type*} (ψ : Vec ι) (ψ' : Vec ι') : Vec (fun k => ι k × ι' k) :=
  fun x => ψ (fun k => (x k).1) * ψ' (fun k => (x k).2)

theorem combineVec_prod {ι' : Fin N → Type*} (φ : (k : Fin N) → ι k → ℂ) (φ' : (k : Fin N) → ι' k → ℂ) :
    combineVec (productVec φ) (productVec φ') = productVec (fun k p => φ k p.1 * φ' k p.2) := by
  funext x
  simp [combineVec, productVec, Finset.prod_mul_distrib]

theorem isUnitVec_combineVec {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    {ψ : Vec ι} {ψ' : Vec ι'} (hψ : IsUnitVec ψ) (hψ' : IsUnitVec ψ') :
    IsUnitVec (combineVec ψ ψ') := by
  classical
  unfold IsUnitVec at *
  let e : Config (fun k => ι k × ι' k) ≃ Config ι × Config ι' :=
    { toFun := fun x => (fun k => (x k).1, fun k => (x k).2)
      invFun := fun p k => (p.1 k, p.2 k)
      left_inv := fun x => by funext k; exact Prod.ext rfl rfl
      right_inv := fun p => by ext k <;> rfl }
  have hsum : (∑ x : Config (fun k => ι k × ι' k), Complex.normSq (combineVec ψ ψ' x))
      = (∑ y : Config ι, Complex.normSq (ψ y)) * (∑ z : Config ι', Complex.normSq (ψ' z)) := by
    have h1 : (∑ x : Config (fun k => ι k × ι' k), Complex.normSq (combineVec ψ ψ' x))
        = ∑ p : Config ι × Config ι', Complex.normSq (ψ p.1) * Complex.normSq (ψ' p.2) := by
      refine Finset.sum_equiv e (fun x => by simp) (fun x _ => ?_)
      simp [e, combineVec, Complex.normSq_mul]
    rw [h1, Fintype.sum_prod_type (fun p : Config ι × Config ι' => Complex.normSq (ψ p.1) * Complex.normSq (ψ' p.2)), Finset.sum_mul_sum]
  rw [hsum, hψ, hψ', mul_one]

theorem proj_combineVec {ι' : Fin N → Type*} (ψ : Vec ι) (ψ' : Vec ι') :
    proj (combineVec ψ ψ') =
      fun x y => (proj ψ) (fun k => (x k).1) (fun k => (y k).1) * (proj ψ') (fun k => (x k).2) (fun k => (y k).2) := by
  ext x y
  simp [proj, vecMulVec, combineVec, Pi.star_apply]
  ring

theorem groupedKron_proj_combine {ι' : Fin N → Type*} (ψ : Vec ι) (ψ' : Vec ι') :
    groupedKron (proj ψ) (proj ψ') = proj (combineVec ψ ψ') := by
  ext x y
  simp [groupedKron, proj_combineVec]

/-- Product decomposition of combined vector from product decompositions. -/
theorem hasProductDecomp_combineVec {ι' : Fin N → Type*} {ψ : Vec ι} {ψ' : Vec ι'}
    {R R' : ℕ} (h : HasProductDecomp ψ R) (h' : HasProductDecomp ψ' R') :
    HasProductDecomp (combineVec ψ ψ') (R * R') := by
  obtain ⟨α, φ, hφ⟩ := h
  obtain ⟨α', φ', hφ'⟩ := h'
  refine ⟨fun p => α (finProdFinEquiv.symm p).1 * α' (finProdFinEquiv.symm p).2, fun p => fun k pq => φ (finProdFinEquiv.symm p).1 k pq.1 * φ' (finProdFinEquiv.symm p).2 k pq.2, ?_⟩
  have hterm : ∀ i j : ℕ, True := by intro i j; trivial
  funext x
  have hx1 : ψ (fun k => (x k).1) * ψ' (fun k => (x k).2)
      = (∑ i, α i * ∏ k, φ i k ((x k).1)) * (∑ j, α' j * ∏ k, φ' j k ((x k).2)) := by
    rw [hφ, hφ']
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec]
  rw [show combineVec ψ ψ' x = ψ (fun k => (x k).1) * ψ' (fun k => (x k).2) from rfl, hx1]
  rw [Finset.sum_mul_sum]
  -- RHS sum over Fin (R*R') : use equiv Fin R × Fin R' ≃ Fin (R*R')
  have hequiv : (∑ p : Fin R × Fin R', (α p.1 * α' p.2) * ∏ k, (φ p.1 k (x k).1 * φ' p.2 k (x k).2))
      = ∑ p : Fin (R * R'), (α (finProdFinEquiv.symm p).1 * α' (finProdFinEquiv.symm p).2) * ∏ k, (φ (finProdFinEquiv.symm p).1 k (x k).1 * φ' (finProdFinEquiv.symm p).2 k (x k).2) := by
    exact (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin R × Fin R' => (α p.1 * α' p.2) * ∏ k, (φ p.1 k (x k).1 * φ' p.2 k (x k).2))).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec]
  rw [← hequiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem tensorRank_combineVec_le {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ : Vec ι) (ψ' : Vec ι') :
    tensorRank (combineVec ψ ψ') ≤ tensorRank ψ * tensorRank ψ' := by
  classical
  have hmem : HasProductDecomp ψ (tensorRank ψ) := by
    have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card ψ⟩
    exact Nat.sInf_mem hne
  have hmem' : HasProductDecomp ψ' (tensorRank ψ') := by
    have hne : ({R : ℕ | HasProductDecomp ψ' R}).Nonempty := ⟨Fintype.card (Config ι'), hasProductDecomp_card ψ'⟩
    exact Nat.sInf_mem hne
  exact Nat.sInf_le (hasProductDecomp_combineVec hmem hmem')

theorem schmidtMeasurePure_combineVec_le {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ : Vec ι) (ψ' : Vec ι') :
    schmidtMeasurePure (combineVec ψ ψ') ≤ schmidtMeasurePure ψ + schmidtMeasurePure ψ' := by
  classical
  unfold schmidtMeasurePure
  by_cases hz : tensorRank (combineVec ψ ψ') = 0
  · rw [hz]; simp
    exact add_nonneg (schmidtMeasurePure_nonneg ψ) (schmidtMeasurePure_nonneg ψ')
  · have hle := tensorRank_combineVec_le ψ ψ'
    by_cases h1 : tensorRank ψ = 0
    · -- then tensorRank combine ≤0 so =0 contradiction
      rw [h1, zero_mul] at hle
      have : tensorRank (combineVec ψ ψ') = 0 := by omega
      exact absurd this hz
    · by_cases h2 : tensorRank ψ' = 0
      · rw [h2, mul_zero] at hle
        have : tensorRank (combineVec ψ ψ') = 0 := by omega
        exact absurd this hz
      · have hp1 : (0:ℝ) < (tensorRank ψ : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank ψ)
        have hp2 : (0:ℝ) < (tensorRank ψ' : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank ψ')
        have hpos : (0:ℝ) < (tensorRank (combineVec ψ ψ') : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank (combineVec ψ ψ'))
        calc Real.logb 2 (tensorRank (combineVec ψ ψ') : ℝ)
            ≤ Real.logb 2 ((tensorRank ψ * tensorRank ψ' : ℕ) : ℝ) := by
              apply Real.logb_le_logb_of_le (by norm_num) hpos
              exact_mod_cast hle
          _ = Real.logb 2 (tensorRank ψ : ℝ) + Real.logb 2 (tensorRank ψ' : ℝ) := by
              rw [Nat.cast_mul, Real.logb_mul hp1.ne' hp2.ne']



/-- Entries of a pure decomposition. -/
theorem pureDecomp_entry {σ : Op ι} {m : ℕ} {p : Fin m → ℝ} {φ : Fin m → Vec ι}
    (hdec : IsPureDecomp σ p φ) (a b : Config ι) :
    σ a b = ∑ j, (p j : ℂ) * (φ j a * starRingEnd ℂ (φ j b)) := by
  obtain ⟨_, _, _, hσ⟩ := hdec
  rw [hσ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec, Matrix.of_apply, Pi.star_apply, smul_eq_mul, starRingEnd_apply]

/-- Key parallelism: terms in a decomposition of a rank-one proj are parallel to ψ. -/
theorem parallel_of_pureDecomp_proj {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (ψ : Vec ι) (hψ : IsUnitVec ψ)
    (hdec : IsPureDecomp (proj ψ) p φ) (j : Fin m) (hp : p j ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ φ j = c • ψ := by
  classical
  obtain ⟨hp0, hpsum, hunit, hσ⟩ := hdec
  have hψne : ψ ≠ 0 := vec_ne_zero_of_unit ψ hψ
  obtain ⟨y0, hy0⟩ : ∃ y0, ψ y0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hψne (funext h)
  have hentry : ∀ a b, (∑ k, (p k : ℂ) * (φ k a * starRingEnd ℂ (φ k b))) = ψ a * starRingEnd ℂ (ψ b) := by
    intro a b
    have h : (proj ψ) a b = ∑ k, (p k : ℂ) * (φ k a * starRingEnd ℂ (φ k b)) := by
      rw [hσ]
      simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec, Matrix.of_apply, Pi.star_apply, smul_eq_mul, starRingEnd_apply]
    simp only [proj, vecMulVec, Matrix.of_apply, Pi.star_apply, starRingEnd_apply] at h
    exact h.symm
  -- weighted vanishing for each x
  have hsum0 : ∀ x : Config ι, (∑ k, p k * Complex.normSq (φ k x * ψ y0 - φ k y0 * ψ x)) = 0 := by
    intro x
    -- complex version
    have hC : (∑ k, (p k : ℂ) * ((φ k x * ψ y0 - φ k y0 * ψ x) * starRingEnd ℂ (φ k x * ψ y0 - φ k y0 * ψ x))) = 0 := by
      have hexpand : ∀ k, (p k : ℂ) * ((φ k x * ψ y0 - φ k y0 * ψ x) * starRingEnd ℂ (φ k x * ψ y0 - φ k y0 * ψ x))
          = (ψ y0 * starRingEnd ℂ (ψ y0)) * ((p k : ℂ) * (φ k x * starRingEnd ℂ (φ k x)))
            - (ψ y0 * starRingEnd ℂ (ψ x)) * ((p k : ℂ) * (φ k x * starRingEnd ℂ (φ k y0)))
            - (ψ x * starRingEnd ℂ (ψ y0)) * ((p k : ℂ) * (φ k y0 * starRingEnd ℂ (φ k x)))
            + (ψ x * starRingEnd ℂ (ψ x)) * ((p k : ℂ) * (φ k y0 * starRingEnd ℂ (φ k y0))) := by
        intro k
        simp only [map_sub, map_mul, starRingEnd_apply]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hexpand k)]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hentry x x, hentry x y0, hentry y0 x, hentry y0 y0]
      ring
    have hcast : ((∑ k, p k * Complex.normSq (φ k x * ψ y0 - φ k y0 * ψ x) : ℝ) : ℂ) = 0 := by
      push_cast
      rw [← hC]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul, starRingEnd_apply]
      ring
    exact_mod_cast hcast
  have hjx : ∀ x : Config ι, φ j x * ψ y0 - φ j y0 * ψ x = 0 := by
    intro x
    have hterm_nonneg : ∀ k ∈ Finset.univ, 0 ≤ p k * Complex.normSq (φ k x * ψ y0 - φ k y0 * ψ x) :=
      fun k _ => mul_nonneg (hp0 k) (Complex.normSq_nonneg _)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp (hsum0 x) j (Finset.mem_univ j)
    have hpj : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm hp)
    have hns : Complex.normSq (φ j x * ψ y0 - φ j y0 * ψ x) = 0 := by
      rcases mul_eq_zero.mp hj0 with h | h
      · exact absurd h hpj.ne'
      · exact h
    exact Complex.normSq_eq_zero.mp hns
  refine ⟨φ j y0 / ψ y0, ?_, ?_⟩
  · intro hc
    have hφ0 : φ j = 0 := by
      funext x
      have h1 := hjx x
      have hc0 : φ j y0 = 0 := by
        have : φ j y0 / ψ y0 = 0 := hc
        exact (div_eq_zero_iff.mp this).resolve_right hy0
      rw [hc0] at h1
      simp only [zero_mul, sub_zero] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hy0
    exact vec_ne_zero_of_unit (φ j) (hunit j) hφ0
  · funext x
    have h1 := hjx x
    simp only [Pi.smul_apply, smul_eq_mul]
    have : φ j x * ψ y0 = φ j y0 * ψ x := by
      have := sub_eq_zero.mp h1; exact this
    rw [div_mul_eq_mul_div, eq_div_iff hy0]
    exact this


/-- E_S of a pure state equals its pure value. -/
theorem schmidtMeasure_proj (ψ : Vec ι) (hψ : IsUnitVec ψ) :
    schmidtMeasure (proj ψ) = schmidtMeasurePure ψ := by
  classical
  apply le_antisymm
  · have hdec : IsPureDecomp (proj ψ) (fun _ : Fin 1 => (1:ℝ)) (fun _ => ψ) := by
      refine ⟨fun _ => by norm_num, by simp, fun _ => hψ, ?_⟩
      simp
    have h := schmidtMeasure_le_of_decomp (proj ψ) (fun _ : Fin 1 => (1:ℝ)) (fun _ => ψ) hdec
    simpa using h
  · -- pure ψ ≤ every value in valueSet
    have hne : (valueSet (proj ψ)).Nonempty := by
      have hdec : IsPureDecomp (proj ψ) (fun _ : Fin 1 => (1:ℝ)) (fun _ => ψ) := by
        refine ⟨fun _ => by norm_num, by simp, fun _ => hψ, ?_⟩
        simp
      exact ⟨∑ j : Fin 1, (fun _ : Fin 1 => (1:ℝ)) j * schmidtMeasurePure ((fun _ => ψ) j), 1, (fun _ => (1:ℝ)), (fun _ => ψ), hdec, rfl⟩
    unfold schmidtMeasure
    apply le_csInf hne
    rintro e ⟨m, p, φ, hdec, rfl⟩
    have hp0 := hdec.1
    have hpsum := hdec.2.1
    have hterm : ∀ j, p j * schmidtMeasurePure (φ j) = p j * schmidtMeasurePure ψ := by
      intro j
      by_cases hj : p j = 0
      · simp [hj]
      · obtain ⟨c, hc, hφ⟩ := parallel_of_pureDecomp_proj p φ ψ hψ hdec j hj
        rw [hφ, schmidtMeasurePure_smul c hc ψ]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul, hpsum, one_mul]


theorem groupedKron_eq_sum {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    {σ : Op ι} {ρ : Op ι'} {m m' : ℕ} {p : Fin m → ℝ} {φ : Fin m → Vec ι}
    {q : Fin m' → ℝ} {φ' : Fin m' → Vec ι'}
    (hdec : IsPureDecomp σ p φ) (hdec' : IsPureDecomp ρ q φ') :
    groupedKron σ ρ = ∑ a : Fin m × Fin m', ((p a.1 * q a.2 : ℝ) : ℂ) • proj (combineVec (φ a.1) (φ' a.2)) := by
  classical
  obtain ⟨hp0, hpsum, hunit, hσ⟩ := hdec
  obtain ⟨hq0, hqsum, hunit', hρ⟩ := hdec'
  ext x y
  simp only [groupedKron, Matrix.sum_apply, Matrix.smul_apply]
  rw [hσ, hρ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec, Matrix.of_apply, Pi.star_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type (fun a : Fin m × Fin m' => ((p a.1 * q a.2 : ℝ) : ℂ) * (combineVec (φ a.1) (φ' a.2) x * star (combineVec (φ a.1) (φ' a.2) y)))]
  rw [Finset.sum_mul_sum (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin m')) (fun i => (p i : ℂ) * (φ i (fun k => (x k).1) * star (φ i (fun k => (y k).1)))) (fun j => (q j : ℂ) * (φ' j (fun k => (x k).2) * star (φ' j (fun k => (y k).2))))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [combineVec, Pi.star_apply, smul_eq_mul]
  rw [star_mul]
  push_cast
  ring

theorem schmidtMeasure_groupedKron_le {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : Op ι) (ρ : Op ι') (hσ : IsDensity σ) (hρ : IsDensity ρ) :
    schmidtMeasure (groupedKron σ ρ) ≤ schmidtMeasure σ + schmidtMeasure ρ := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, p, φ, hdec, hnear⟩ := exists_near_optimal σ hσ (show (0:ℝ) < ε/2 by linarith)
  obtain ⟨m', q, φ', hdec', hnear'⟩ := exists_near_optimal ρ hρ (show (0:ℝ) < ε/2 by linarith)
  let P : Fin (m * m') → ℝ := fun a => p (finProdFinEquiv.symm a).1 * q (finProdFinEquiv.symm a).2
  let Φ : Fin (m * m') → Vec (fun k => ι k × ι' k) := fun a => combineVec (φ (finProdFinEquiv.symm a).1) (φ' (finProdFinEquiv.symm a).2)
  have hP0 : ∀ a, 0 ≤ P a := fun a => mul_nonneg (hdec.1 _) (hdec'.1 _)
  have hPsum : ∑ a, P a = 1 := by
    have h1 : (∑ a, P a) = ∑ a : Fin m × Fin m', p a.1 * q a.2 := by
      show (∑ a, p (finProdFinEquiv.symm a).1 * q (finProdFinEquiv.symm a).2) = _
      exact Equiv.sum_comp finProdFinEquiv.symm (fun a : Fin m × Fin m' => p a.1 * q a.2)
    rw [h1, Fintype.sum_prod_type (fun a : Fin m × Fin m' => p a.1 * q a.2)]
    have hterm : ∀ x : Fin m, (∑ y, p x * q y) = p x * (∑ y, q y) := fun x => (Finset.mul_sum Finset.univ q (p x)).symm
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    simp [hdec.2.1, hdec'.2.1]
  have hΦunit : ∀ a, IsUnitVec (Φ a) := fun a => isUnitVec_combineVec (hdec.2.2.1 _) (hdec'.2.2.1 _)
  have hmat : groupedKron σ ρ = ∑ a, ((P a : ℝ) : ℂ) • proj (Φ a) := by
    rw [groupedKron_eq_sum hdec hdec']
    symm
    have h := Equiv.sum_comp finProdFinEquiv.symm (fun a : Fin m × Fin m' => ((p a.1 * q a.2 : ℝ) : ℂ) • proj (combineVec (φ a.1) (φ' a.2)))
    show (∑ a, ((p (finProdFinEquiv.symm a).1 * q (finProdFinEquiv.symm a).2 : ℝ) : ℂ) • proj (combineVec (φ (finProdFinEquiv.symm a).1) (φ' (finProdFinEquiv.symm a).2))) = _
    exact h
  have hdecomp : IsPureDecomp (groupedKron σ ρ) P Φ := ⟨hP0, hPsum, hΦunit, hmat⟩
  have hle := schmidtMeasure_le_of_decomp _ P Φ hdecomp
  refine hle.trans ?_
  have hval : (∑ a, P a * schmidtMeasurePure (Φ a))
      ≤ ∑ a : Fin m × Fin m', (p a.1 * q a.2) * (schmidtMeasurePure (φ a.1) + schmidtMeasurePure (φ' a.2)) := by
    have h1 : (∑ a, P a * schmidtMeasurePure (Φ a))
        = ∑ a : Fin m × Fin m', (p a.1 * q a.2) * schmidtMeasurePure (combineVec (φ a.1) (φ' a.2)) := by
      show (∑ a, (p (finProdFinEquiv.symm a).1 * q (finProdFinEquiv.symm a).2) * schmidtMeasurePure (combineVec (φ (finProdFinEquiv.symm a).1) (φ' (finProdFinEquiv.symm a).2))) = _
      exact Equiv.sum_comp finProdFinEquiv.symm (fun a : Fin m × Fin m' => (p a.1 * q a.2) * schmidtMeasurePure (combineVec (φ a.1) (φ' a.2)))
    rw [h1]
    refine Finset.sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_left (schmidtMeasurePure_combineVec_le (φ a.1) (φ' a.2)) (mul_nonneg (hdec.1 _) (hdec'.1 _))
  refine hval.trans ?_
  have hsplit : (∑ a : Fin m × Fin m', (p a.1 * q a.2) * (schmidtMeasurePure (φ a.1) + schmidtMeasurePure (φ' a.2)))
      = (∑ i, p i * schmidtMeasurePure (φ i)) * (∑ j, q j) + (∑ i, p i) * (∑ j, q j * schmidtMeasurePure (φ' j)) := by
    rw [Fintype.sum_prod_type (fun a : Fin m × Fin m' => (p a.1 * q a.2) * (schmidtMeasurePure (φ a.1) + schmidtMeasurePure (φ' a.2)))]
    have hterm : ∀ x : Fin m, (∑ y, (p x * q y) * (schmidtMeasurePure (φ x) + schmidtMeasurePure (φ' y)))
        = (p x * schmidtMeasurePure (φ x)) * (∑ j, q j) + p x * (∑ j, q j * schmidtMeasurePure (φ' j)) := by
      intro x
      have h1 : (∑ y, (p x * q y) * (schmidtMeasurePure (φ x) + schmidtMeasurePure (φ' y)))
          = ∑ y, ((p x * schmidtMeasurePure (φ x)) * q y + p x * (q y * schmidtMeasurePure (φ' y))) := by
        refine Finset.sum_congr rfl fun y _ => ?_; ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib]
    congr 1
    · exact (Finset.sum_mul Finset.univ (fun i => p i * schmidtMeasurePure (φ i)) (∑ j, q j)).symm
    · exact (Finset.sum_mul Finset.univ p (∑ j, q j * schmidtMeasurePure (φ' j))).symm
  rw [hsplit, hdec.2.1, hdec'.2.1]
  simp only [mul_one, one_mul]
  linarith [hnear, hnear']

theorem lemma_2_21_proved {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : Op ι) (ρ : Op ι') (hσ : IsDensity σ) (hρ : IsDensity ρ) :
    schmidtMeasure (groupedKron σ ρ) ≤ schmidtMeasure σ + schmidtMeasure ρ :=
  schmidtMeasure_groupedKron_le σ ρ hσ hρ

/-- Tensor power of a vector: `ψ^{⊗n}` grouped by parties. -/
def powVec (ψ : Vec ι) (n : ℕ) : Vec (fun k => Fin n → ι k) :=
  fun x => ∏ c : Fin n, ψ (fun k => x k c)

theorem powVec_prod {φ : (k : Fin N) → ι k → ℂ} (n : ℕ) :
    powVec (productVec φ) n = productVec (fun k f => ∏ c : Fin n, φ k (f c)) := by
  funext x
  simp only [powVec, productVec]
  rw [Finset.prod_comm]

theorem isUnitVec_powVec (ψ : Vec ι) (hψ : IsUnitVec ψ) (n : ℕ) :
    IsUnitVec (powVec ψ n) := by
  classical
  unfold IsUnitVec at *
  -- equiv Config(fun k => Fin n → ι k) ≃ (Fin n → Config ι)
  let e : Config (fun k => Fin n → ι k) ≃ (Fin n → Config ι) :=
    { toFun := fun x c k => x k c
      invFun := fun y k c => y c k
      left_inv := fun x => by funext k c; rfl
      right_inv := fun y => by funext c k; rfl }
  have h1 : (∑ x : Config (fun k => Fin n → ι k), Complex.normSq (powVec ψ n x))
      = ∑ y : Fin n → Config ι, ∏ c : Fin n, Complex.normSq (ψ (y c)) := by
    refine Finset.sum_equiv e (fun x => by simp) (fun x _ => ?_)
    show Complex.normSq (∏ c : Fin n, ψ (fun k => x k c)) = ∏ c : Fin n, Complex.normSq (ψ (e x c))
    rw [map_prod Complex.normSq (fun c => ψ (fun k => x k c)) Finset.univ]
    rfl
  rw [h1, ← Fintype.prod_sum (fun c (y : Config ι) => Complex.normSq (ψ y))]
  simp only [hψ, Finset.prod_const_one]

theorem proj_powVec (ψ : Vec ι) (n : ℕ) :
    proj (powVec ψ n) = tensorPow (proj ψ) n := by
  ext x y
  simp only [proj, vecMulVec, powVec, tensorPow, Pi.star_apply, Matrix.of_apply, smul_eq_mul]
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem hasProductDecomp_powVec {ψ : Vec ι} {R : ℕ} (h : HasProductDecomp ψ R) (n : ℕ) :
    HasProductDecomp (powVec ψ n) (R ^ n) := by
  obtain ⟨α, φ, hφ⟩ := h
  classical
  refine ⟨fun a => ∏ c : Fin n, α ((finFunctionFinEquiv.symm a) c),
    fun a k f => ∏ c : Fin n, φ ((finFunctionFinEquiv.symm a) c) k (f c), ?_⟩
  funext x
  have hx : powVec ψ n x = ∏ c : Fin n, (∑ i, α i * ∏ k, φ i k (x k c)) := by
    simp only [powVec]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [hφ]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec]
  rw [hx, Fintype.prod_sum (fun c i => α i * ∏ k, φ i k (x k c))]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec]
  have he := Equiv.sum_comp finFunctionFinEquiv.symm (fun f : Fin n → Fin R => ∏ c, (α (f c) * ∏ k, φ (f c) k (x k c)))
  rw [← he]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]

theorem tensorRank_powVec_le (ψ : Vec ι) (n : ℕ) :
    tensorRank (powVec ψ n) ≤ (tensorRank ψ) ^ n := by
  classical
  have hmem : HasProductDecomp ψ (tensorRank ψ) := by
    have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card ψ⟩
    exact Nat.sInf_mem hne
  exact Nat.sInf_le (hasProductDecomp_powVec hmem n)

theorem schmidtMeasurePure_powVec_le (ψ : Vec ι) (n : ℕ) :
    schmidtMeasurePure (powVec ψ n) ≤ n * schmidtMeasurePure ψ := by
  classical
  unfold schmidtMeasurePure
  have hle := tensorRank_powVec_le ψ n
  by_cases hz : tensorRank (powVec ψ n) = 0
  · rw [hz]; simp
    exact mul_nonneg (by exact_mod_cast Nat.zero_le n) (schmidtMeasurePure_nonneg ψ)
  · by_cases h1 : tensorRank ψ = 0
    · by_cases hn : n = 0
      · subst hn
        simp only [pow_zero] at hle
        have h1le : tensorRank (powVec ψ 0) = 1 := by omega
        rw [h1le]; simp
      · have : (tensorRank ψ) ^ n = 0 := by rw [h1]; exact zero_pow (by omega)
        rw [this] at hle; omega
    · have hp : (0:ℝ) < (tensorRank ψ : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank ψ)
      have hpos : (0:ℝ) < (tensorRank (powVec ψ n) : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank (powVec ψ n))
      calc Real.logb 2 (tensorRank (powVec ψ n) : ℝ)
          ≤ Real.logb 2 (((tensorRank ψ) ^ n : ℕ) : ℝ) := by
            apply Real.logb_le_logb_of_le (by norm_num) hpos
            exact_mod_cast hle
        _ = n * Real.logb 2 (tensorRank ψ : ℝ) := by
            rw [Nat.cast_pow, Real.logb_pow]

theorem lemma_2_19_ineq {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ₁ : Vec ι) (ψ₂ : Vec ι') (h₁ : IsUnitVec ψ₁) (h₂ : IsUnitVec ψ₂) (n m : ℕ) :
    schmidtMeasure (groupedKron (tensorPow (proj ψ₁) n) (tensorPow (proj ψ₂) m)) ≤
        n * schmidtMeasure (proj ψ₁) + m * schmidtMeasure (proj ψ₂) := by
  have hgroup : groupedKron (tensorPow (proj ψ₁) n) (tensorPow (proj ψ₂) m)
      = proj (combineVec (powVec ψ₁ n) (powVec ψ₂ m)) := by
    rw [← proj_powVec ψ₁ n, ← proj_powVec ψ₂ m, groupedKron_proj_combine]
  rw [hgroup, schmidtMeasure_proj _ (isUnitVec_combineVec (isUnitVec_powVec ψ₁ h₁ n) (isUnitVec_powVec ψ₂ h₂ m))]
  rw [schmidtMeasure_proj ψ₁ h₁, schmidtMeasure_proj ψ₂ h₂]
  exact (schmidtMeasurePure_combineVec_le _ _).trans
    (add_le_add (schmidtMeasurePure_powVec_le ψ₁ n) (schmidtMeasurePure_powVec_le ψ₂ m))

theorem schmidtMeasure_tensorPow_proj_le {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ : Vec ι') (hψ : IsUnitVec ψ) (m : ℕ) :
    schmidtMeasure (tensorPow (proj ψ) m) ≤ m * schmidtMeasure (proj ψ) := by
  rw [← proj_powVec ψ m, schmidtMeasure_proj _ (isUnitVec_powVec ψ hψ m), schmidtMeasure_proj ψ hψ]
  exact schmidtMeasurePure_powVec_le ψ m

theorem tensorPow_pureDecomp {σ : Op ι} {m : ℕ} {p : Fin m → ℝ} {φ : Fin m → Vec ι}
    (hdec : IsPureDecomp σ p φ) (hψunit : ∀ j, IsUnitVec (φ j)) (n : ℕ) :
    IsPureDecomp (tensorPow σ n)
      (fun a => ∏ c : Fin n, p ((finFunctionFinEquiv.symm a) c))
      (fun a x => ∏ c : Fin n, φ ((finFunctionFinEquiv.symm a) c) (fun k => x k c)) := by
  classical
  obtain ⟨hp0, hpsum, hunit, hσ⟩ := hdec
  refine ⟨fun a => Finset.prod_nonneg fun c _ => hp0 _, ?_, ?_, ?_⟩
  · -- ∑_a ∏_c p_{f c} = ∏_c ∑_j p_j = 1
    have h1 : (∑ a, ∏ c : Fin n, p ((finFunctionFinEquiv.symm a) c))
        = ∑ f : Fin n → Fin m, ∏ c : Fin n, p (f c) :=
      Equiv.sum_comp finFunctionFinEquiv.symm (fun f : Fin n → Fin m => ∏ c : Fin n, p (f c))
    rw [h1, ← Fintype.prod_sum (fun c j => p j), hpsum]
    simp
  · intro a
    -- unit: equiv trick
    unfold IsUnitVec at *
    let e : Config (fun k => Fin n → ι k) ≃ (Fin n → Config ι) :=
      { toFun := fun x c k => x k c
        invFun := fun y k c => y c k
        left_inv := fun x => by funext k c; rfl
        right_inv := fun y => by funext c k; rfl }
    have h1 : (∑ x : Config (fun k => Fin n → ι k), Complex.normSq (∏ c : Fin n, φ ((finFunctionFinEquiv.symm a) c) (fun k => x k c)))
        = ∑ y : Fin n → Config ι, ∏ c : Fin n, Complex.normSq (φ ((finFunctionFinEquiv.symm a) c) (y c)) := by
      refine Finset.sum_equiv e (fun x => by simp) (fun x _ => ?_)
      show Complex.normSq (∏ c : Fin n, φ ((finFunctionFinEquiv.symm a) c) (fun k => x k c)) = ∏ c : Fin n, Complex.normSq (φ ((finFunctionFinEquiv.symm a) c) (e x c))
      rw [map_prod Complex.normSq (fun c => φ ((finFunctionFinEquiv.symm a) c) (fun k => x k c)) Finset.univ]
      rfl
    rw [h1, ← Fintype.prod_sum (fun c (y : Config ι) => Complex.normSq (φ ((finFunctionFinEquiv.symm a) c) y))]
    simp [hunit]
  · ext x y
    simp only [tensorPow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hσ]
    simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec, Matrix.of_apply, Pi.star_apply, smul_eq_mul]
    rw [Fintype.prod_sum (fun c j => (p j : ℂ) * (φ j (fun k => x k c) * star (φ j (fun k => y k c))))]
    have he := Equiv.sum_comp finFunctionFinEquiv.symm (fun f : Fin n → Fin m => ∏ c : Fin n, ((p (f c) : ℂ) * (φ (f c) (fun k => x k c) * star (φ (f c) (fun k => y k c)))))
    rw [← he]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · push_cast; rfl
    · rw [star_prod, ← Finset.prod_mul_distrib]

theorem tensorPow_fullySeparable {σ : Op ι} (hσ : IsFullySeparable σ) (n : ℕ) :
    IsFullySeparable (tensorPow σ n) := by
  obtain ⟨m, p, φ, hdec, hprod⟩ := hσ
  refine ⟨m ^ n, _, _, tensorPow_pureDecomp hdec (fun j => hdec.2.2.1 j) n, ?_⟩
  intro a
  -- Φ a x = ∏_c φ_{f c} (fun k => x k c); each φ_{f c} = productVec (φ0_{f c})
  have hchoice : ∀ c : Fin n, ∃ φ0 : (k : Fin N) → ι k → ℂ, φ ((finFunctionFinEquiv.symm a) c) = productVec φ0 :=
    fun c => hprod _
  choose φ0 hφ0 using hchoice
  refine ⟨fun k f => ∏ c : Fin n, φ0 c k (f c), ?_⟩
  funext x
  simp only [productVec]
  have hpc : (∏ c : Fin n, ∏ k : Fin N, φ0 c k (x k c)) = ∏ k : Fin N, ∏ c : Fin n, φ0 c k (x k c) :=
    Finset.prod_comm
  rw [← hpc]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [hφ0 c]
  rfl

theorem trace_tensorPow (σ : Op ι) (n : ℕ) :
    (tensorPow σ n).trace = (σ.trace) ^ n := by
  classical
  simp only [Matrix.trace, Matrix.diag, tensorPow]
  let e : Config (fun k => Fin n → ι k) ≃ (Fin n → Config ι) :=
    { toFun := fun x c k => x k c
      invFun := fun y k c => y c k
      left_inv := fun x => by funext k c; rfl
      right_inv := fun y => by funext c k; rfl }
  have h1 : (∑ x : Config (fun k => Fin n → ι k), ∏ c : Fin n, σ (fun k => x k c) (fun k => x k c))
      = ∑ y : Fin n → Config ι, ∏ c : Fin n, σ (y c) (y c) := by
    refine Finset.sum_equiv e (fun x => by simp) (fun x _ => ?_)
    rfl
  rw [h1, ← Fintype.prod_sum (fun c (u : Config ι) => σ u u)]
  simp [Matrix.trace, Matrix.diag, Finset.prod_const]

theorem isDensity_tensorPow_of_separable {σ : Op ι} (hσ : IsFullySeparable σ) (n : ℕ) :
    IsDensity (tensorPow σ n) := by
  obtain ⟨m, p, φ, hdec, -⟩ := hσ
  exact isDensity_of_pureDecomp _ _ _ (tensorPow_pureDecomp hdec (fun j => hdec.2.2.1 j) n)

theorem schmidtMeasure_tensorPow_of_separable {σ : Op ι} (hσ : IsFullySeparable σ) (n : ℕ) :
    schmidtMeasure (tensorPow σ n) = 0 :=
  schmidtMeasure_of_fullySeparable _ (tensorPow_fullySeparable hσ n)

/-- Evaluate a combined vector at a fixed first-system configuration. -/
def evalVec {ι' : Fin N → Type*} (u : Config ι) (ξ : Vec (fun k => ι k × ι' k)) : Vec ι' :=
  fun y => ξ (fun k => (u k, y k))

theorem tensorRank_evalVec_le {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (u : Config ι) (ξ : Vec (fun k => ι k × ι' k)) :
    tensorRank (evalVec u ξ) ≤ tensorRank ξ := by
  classical
  have hmem : HasProductDecomp ξ (tensorRank ξ) := by
    have hne : ({R : ℕ | HasProductDecomp ξ R}).Nonempty := ⟨Fintype.card (Config (fun k => ι k × ι' k)), hasProductDecomp_card ξ⟩
    exact Nat.sInf_mem hne
  obtain ⟨α, Φ, hΦ⟩ := hmem
  have hmem2 : HasProductDecomp (evalVec u ξ) (tensorRank ξ) := by
    refine ⟨α, fun i k y => Φ i k (u k, y), ?_⟩
    funext y
    have hy : evalVec u ξ y = ξ (fun k => (u k, y k)) := rfl
    rw [hy]
    conv_lhs => rw [hΦ]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec]
  exact Nat.sInf_le hmem2

theorem schmidtMeasurePure_evalVec_le {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (u : Config ι) (ξ : Vec (fun k => ι k × ι' k)) :
    schmidtMeasurePure (evalVec u ξ) ≤ schmidtMeasurePure ξ := by
  classical
  unfold schmidtMeasurePure
  by_cases hz : tensorRank (evalVec u ξ) = 0
  · rw [hz]; simp
    exact schmidtMeasurePure_nonneg ξ
  · have hle := tensorRank_evalVec_le u ξ
    have hpos : (0:ℝ) < (tensorRank (evalVec u ξ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank (evalVec u ξ))
    exact Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hle)

theorem sum_normSq_evalVec {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ξ : Vec (fun k => ι k × ι' k)) (hξ : IsUnitVec ξ) (u : Config ι) :
    (∑ y, Complex.normSq (evalVec u ξ y)) + ∑ u' ∈ Finset.univ.erase u, (∑ y, Complex.normSq (evalVec u' ξ y)) = 1 := by
  classical
  unfold IsUnitVec at hξ
  let e : Config (fun k => ι k × ι' k) ≃ Config ι × Config ι' :=
    { toFun := fun x => (fun k => (x k).1, fun k => (x k).2)
      invFun := fun p k => (p.1 k, p.2 k)
      left_inv := fun x => by funext k; exact Prod.ext rfl rfl
      right_inv := fun p => by ext k <;> rfl }
  have h1 : (∑ x : Config (fun k => ι k × ι' k), Complex.normSq (ξ x))
      = ∑ p : Config ι × Config ι', Complex.normSq (ξ (fun k => (p.1 k, p.2 k))) :=
    Finset.sum_equiv e (fun x => by simp) (fun x _ => by simp [e])
  rw [h1] at hξ
  rw [Fintype.sum_prod_type (fun p : Config ι × Config ι' => Complex.normSq (ξ (fun k => (p.1 k, p.2 k))))] at hξ
  simp only [evalVec]
  rw [← hξ]
  exact Finset.add_sum_erase Finset.univ (fun u' => ∑ y : Config ι', Complex.normSq (ξ (fun k => (u' k, y k)))) (Finset.mem_univ u)

theorem schmidtMeasure_groupedKron_tensorPow_sep_ge {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    {σ : Op ι} (hσ : IsFullySeparable σ) (θ : Vec ι') (hθ : IsUnitVec θ) (n : ℕ) :
    schmidtMeasurePure θ ≤ schmidtMeasure (groupedKron (tensorPow σ n) (proj θ)) := by
  classical
  -- abbreviations
  set A := tensorPow σ n with hAdef
  have hσdens : IsDensity σ := by
    obtain ⟨m, p, φ, hdec, -⟩ := hσ
    exact isDensity_of_pureDecomp σ p φ hdec
  have htrA : A.trace = 1 := by
    rw [hAdef, trace_tensorPow, hσdens.2]; simp
  -- Config ι' nonempty (θ unit)
  have hne' : Nonempty (Config ι') := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : (∑ y, Complex.normSq (θ y)) = 0 := by simp [Matrix.trace]
    unfold IsUnitVec at hθ
    rw [this] at hθ
    exact one_ne_zero hθ.symm
  obtain ⟨y0⟩ := hne'
  -- valueSet nonempty: grouped decomp from tensorPow decomp × single
  have hAdec : ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec (fun k => Fin n → ι k)), IsPureDecomp A p φ := by
    obtain ⟨m, p, φ, hdec, -⟩ := hσ
    exact ⟨m ^ n, _, _, tensorPow_pureDecomp hdec (fun j => hdec.2.2.1 j) n⟩
  obtain ⟨ma, pa, φa, hdecA⟩ := hAdec
  have hθdec : IsPureDecomp (proj θ) (fun _ : Fin 1 => (1:ℝ)) (fun _ => θ) := by
    refine ⟨fun _ => by norm_num, by simp, fun _ => hθ, ?_⟩
    simp
  obtain ⟨P0, Φ0, hdec0, -⟩ : ∃ (P : Fin (ma * 1) → ℝ) (Φ : Fin (ma * 1) → Vec (fun k => (Fin n → ι k) × ι' k)),
      IsPureDecomp (groupedKron A (proj θ)) P Φ ∧ True := by
    have h := groupedKron_eq_sum hdecA hθdec
    refine ⟨fun a => pa (finProdFinEquiv.symm a).1 * (1:ℝ), fun a => combineVec (φa (finProdFinEquiv.symm a).1) θ, ?_, trivial⟩
    refine ⟨fun a => mul_nonneg (hdecA.1 _) (by norm_num), ?_, fun a => isUnitVec_combineVec (hdecA.2.2.1 _) hθ, ?_⟩
    · have h1 : (∑ a : Fin (ma * 1), pa (finProdFinEquiv.symm a).1 * (1:ℝ)) = ∑ a : Fin ma × Fin 1, pa a.1 * (1:ℝ) := by
        exact Equiv.sum_comp finProdFinEquiv.symm (fun a : Fin ma × Fin 1 => pa a.1 * (1:ℝ))
      rw [h1, Fintype.sum_prod_type (fun a : Fin ma × Fin 1 => pa a.1 * (1:ℝ))]
      simp [hdecA.2.1]
    · rw [h]
      symm
      have he := Equiv.sum_comp finProdFinEquiv.symm (fun a : Fin ma × Fin 1 => ((pa a.1 * (fun _ : Fin 1 => (1:ℝ)) a.2 : ℝ) : ℂ) • proj (combineVec (φa a.1) ((fun _ => θ) a.2)))
      rw [← he]
  have hne : (valueSet (groupedKron A (proj θ))).Nonempty :=
    ⟨∑ j, P0 j * schmidtMeasurePure (Φ0 j), ma * 1, P0, Φ0, hdec0, rfl⟩
  -- unfold schmidtMeasure as sInf valueSet
  show schmidtMeasurePure θ ≤ sInf (valueSet (groupedKron A (proj θ)))
  apply le_csInf hne
  rintro e ⟨mb, qb, ξb, hdecb, rfl⟩
  -- marginal decomp of proj θ
  obtain ⟨hq0, hqsum, hξunit, hmat⟩ := hdecb
  -- index Fin (mb * card) via equiv with Fin mb × Config (fun k => Fin n → ι k)
  let U := Config (fun k => Fin n → ι k)
  let cU := Fintype.card U
  let eU := Fintype.equivFin U
  let idx : Fin mb × U ≃ Fin (mb * cU) := (Equiv.prodCongr (Equiv.refl _) eU).trans finProdFinEquiv
  -- r_{b,u}
  let r : Fin mb → U → ℝ := fun b u => ∑ y, Complex.normSq (evalVec u (ξb b) y)
  have hr_nonneg : ∀ b u, 0 ≤ r b u := fun b u => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
  have hsum_r : ∀ b, (∑ u, r b u) = 1 := by
    intro b
    have h := sum_normSq_evalVec (ι' := ι') (ξb b) (hξunit b)
    -- sum over all u = term u0 + erase sum; use add_sum_erase for arbitrary u0
    obtain ⟨u0⟩ : Nonempty U := by
      by_contra hne2
      rw [not_nonempty_iff] at hne2
      have htr0 : A.trace = 0 := by simp [Matrix.trace, hne2]
      rw [htr0] at htrA
      exact one_ne_zero htrA.symm
    have h1 := h u0
    simp only [evalVec, r] at h1 ⊢
    rw [← h1]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0)).symm
  -- decomp weights/vectors
  let P : Fin (mb * cU) → ℝ := fun a => qb (idx.symm a).1 * r (idx.symm a).1 ((idx.symm a).2)
  let Φ : Fin (mb * cU) → Vec ι' := fun a =>
    if r (idx.symm a).1 ((idx.symm a).2) = 0 then (fun y => if y = y0 then (1:ℂ) else 0)
    else ((Real.sqrt (r (idx.symm a).1 ((idx.symm a).2)))⁻¹ : ℂ) • evalVec ((idx.symm a).2) (ξb (idx.symm a).1)
  have hP0 : ∀ a, 0 ≤ P a := fun a => mul_nonneg (hq0 _) (hr_nonneg _ _)
  have hPsum : ∑ a, P a = 1 := by
    have h1 : (∑ a, P a) = ∑ bu : Fin mb × U, qb bu.1 * r bu.1 bu.2 := by
      have he := Equiv.sum_comp idx.symm (fun bu : Fin mb × U => qb bu.1 * r bu.1 bu.2)
      exact he
    rw [h1, Fintype.sum_prod_type (fun bu : Fin mb × U => qb bu.1 * r bu.1 bu.2)]
    have hterm : ∀ b : Fin mb, (∑ u, qb b * r b u) = qb b * (∑ u, r b u) := fun b => (Finset.mul_sum Finset.univ _ _).symm
    rw [Finset.sum_congr rfl (fun b _ => hterm b)]
    simp [hsum_r, hqsum]
  have hΦunit : ∀ a, IsUnitVec (Φ a) := by
    intro a
    by_cases ha : r (idx.symm a).1 ((idx.symm a).2) = 0
    · simp only [Φ, ha, if_true]
      exact basisVec_unit y0
    · have hpos : 0 < r (idx.symm a).1 ((idx.symm a).2) := lt_of_le_of_ne (hr_nonneg _ _) (Ne.symm ha)
      simp only [Φ, ha, if_false]
      exact isUnitVec_scaled hpos _ rfl
  have hterm_eq : ∀ a, ((P a : ℝ) : ℂ) • proj (Φ a)
      = ((qb (idx.symm a).1 : ℝ) : ℂ) • proj (evalVec ((idx.symm a).2) (ξb (idx.symm a).1)) := by
    intro a
    by_cases ha : r (idx.symm a).1 ((idx.symm a).2) = 0
    · have hev0 : evalVec ((idx.symm a).2) (ξb (idx.symm a).1) = 0 := by
        funext y
        have h0 : Complex.normSq (evalVec ((idx.symm a).2) (ξb (idx.symm a).1) y) = 0 := by
          have hr0 : (∑ y, Complex.normSq (evalVec ((idx.symm a).2) (ξb (idx.symm a).1) y)) = 0 := ha
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg _)).mp hr0 y (Finset.mem_univ y)
        simpa using Complex.normSq_eq_zero.mp h0
      simp [Φ, ha, P, hev0, proj]
    · have hpos : 0 < r (idx.symm a).1 ((idx.symm a).2) := lt_of_le_of_ne (hr_nonneg _ _) (Ne.symm ha)
      simp only [Φ, ha, if_false, P]
      rw [← scaled_proj hpos]
      rw [smul_smul]
      congr 1
      push_cast
      have hne0 : ((r (idx.symm a).1 ((idx.symm a).2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
      rw [mul_assoc, mul_inv_cancel₀ hne0, mul_one]
  -- matrix equality: proj θ = ∑_a P a • proj (Φ a)
  have hmatθ : proj θ = ∑ a, ((P a : ℝ) : ℂ) • proj (Φ a) := by
    -- RHS = ∑_{b,u} qb * r • ... = ∑_{b,u} qb • proj(eval) [scaled] 
    have hRHS1 : (∑ a, ((P a : ℝ) : ℂ) • proj (Φ a))
        = ∑ bu : Fin mb × U, ((qb bu.1 : ℝ) : ℂ) • proj (evalVec bu.2 (ξb bu.1)) := by
      have he := Equiv.sum_comp idx.symm (fun bu : Fin mb × U => ((qb bu.1 : ℝ) : ℂ) • proj (evalVec bu.2 (ξb bu.1)))
      rw [← he]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hterm_eq a]
    rw [hRHS1, Fintype.sum_prod_type (fun bu : Fin mb × U => ((qb bu.1 : ℝ) : ℂ) • proj (evalVec bu.2 (ξb bu.1)))]
    -- entrywise show = proj θ via marginal of hmat
    ext y y'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hentry : ∀ u : U, ((∑ b, ((qb b : ℝ) : ℂ) • proj (evalVec u (ξb b))) y y')
        = ∑ b, ((qb b : ℝ) : ℂ) * (evalVec u (ξb b) y * starRingEnd ℂ (evalVec u (ξb b) y')) := by
      intro u
      simp only [proj, vecMulVec, Matrix.of_apply, Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, starRingEnd_apply]
    have hL : (proj θ) y y' = θ y * starRingEnd ℂ (θ y') := by simp only [proj, vecMulVec, Matrix.of_apply, Pi.star_apply, starRingEnd_apply]
    have hmarg : (∑ u : U, groupedKron A (proj θ) (fun k => (u k, y k)) (fun k => (u k, y' k))) = θ y * starRingEnd ℂ (θ y') := by
      have h1 : (∑ u : U, groupedKron A (proj θ) (fun k => (u k, y k)) (fun k => (u k, y' k)))
          = (∑ u : U, A u u) * ((proj θ) y y') := by
        simp only [groupedKron]
        rw [Finset.sum_mul]
      rw [h1]
      have htr : (∑ u : U, A u u) = 1 := by
        have htr2 : A.trace = ∑ u : U, A u u := rfl
        rw [htrA] at htr2
        exact_mod_cast htr2.symm
      rw [htr, one_mul]
      simp only [proj, vecMulVec, Matrix.of_apply, Pi.star_apply, starRingEnd_apply]
    -- entries of RHS sum
    have hRentry : ((∑ b, ∑ u : U, ((qb b : ℝ) : ℂ) • proj (evalVec u (ξb b))) y y')
        = ∑ u : U, groupedKron A (proj θ) (fun k => (u k, y k)) (fun k => (u k, y' k)) := by
      rw [hmat]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, groupedKron, proj, vecMulVec, Matrix.of_apply, Pi.star_apply, smul_eq_mul, evalVec]
      rw [Finset.sum_comm]
    rw [hL, ← hmarg, ← hRentry]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hdecompθ : IsPureDecomp (proj θ) P Φ := ⟨hP0, hPsum, hΦunit, hmatθ⟩
  have hle1 : schmidtMeasurePure θ ≤ ∑ a, P a * schmidtMeasurePure (Φ a) := by
    rw [← schmidtMeasure_proj θ hθ]
    exact schmidtMeasure_le_of_decomp _ P Φ hdecompθ
  refine hle1.trans ?_
  -- value bound: ∑_{b,u} qb r pure(Φ) ≤ ∑_b qb pure(ξb)
  have hval_eq : (∑ a, P a * schmidtMeasurePure (Φ a))
      = ∑ bu : Fin mb × U, (qb bu.1 * r bu.1 bu.2) * schmidtMeasurePure (if r bu.1 bu.2 = 0 then (fun y => if y = y0 then (1:ℂ) else 0) else ((Real.sqrt (r bu.1 bu.2))⁻¹ : ℂ) • evalVec bu.2 (ξb bu.1)) := by
    have he := Equiv.sum_comp idx.symm (fun bu : Fin mb × U => (qb bu.1 * r bu.1 bu.2) * schmidtMeasurePure (if r bu.1 bu.2 = 0 then (fun y => if y = y0 then (1:ℂ) else 0) else ((Real.sqrt (r bu.1 bu.2))⁻¹ : ℂ) • evalVec bu.2 (ξb bu.1)))
    rw [← he]
  rw [hval_eq, Fintype.sum_prod_type (fun bu : Fin mb × U => (qb bu.1 * r bu.1 bu.2) * schmidtMeasurePure (if r bu.1 bu.2 = 0 then (fun y => if y = y0 then (1:ℂ) else 0) else ((Real.sqrt (r bu.1 bu.2))⁻¹ : ℂ) • evalVec bu.2 (ξb bu.1)))]
  refine Finset.sum_le_sum fun b _ => ?_
  have hterm_bound : ∀ u : U, (qb b * r b u) * schmidtMeasurePure (if r b u = 0 then (fun y => if y = y0 then (1:ℂ) else 0) else ((Real.sqrt (r b u))⁻¹ : ℂ) • evalVec u (ξb b))
      ≤ qb b * (r b u * schmidtMeasurePure (ξb b)) := by
    intro u
    by_cases hu : r b u = 0
    · simp [hu]
    · have hpos : 0 < r b u := lt_of_le_of_ne (hr_nonneg b u) (Ne.symm hu)
      simp only [hu, if_false]
      rw [schmidtMeasurePure_smul _ (by norm_cast; exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne' : (((Real.sqrt (r b u))⁻¹ : ℂ)) ≠ 0)]
      have hle := schmidtMeasurePure_evalVec_le u (ξb b)
      have hqb := hq0 b
      have : (qb b * r b u) * schmidtMeasurePure (evalVec u (ξb b)) ≤ (qb b * r b u) * schmidtMeasurePure (ξb b) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hqb (hr_nonneg b u))
      refine this.trans_eq (by ring)
  refine (Finset.sum_le_sum fun u _ => hterm_bound u).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_r b, one_mul]

theorem lemma_2_20_parts {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : Op ι) (hσ : IsFullySeparable σ) (ψ : Vec ι') (hψ : IsUnitVec ψ) (n m : ℕ) :
    schmidtMeasure (groupedKron (tensorPow σ n) (tensorPow (proj ψ) m)) =
        schmidtMeasure (tensorPow (proj ψ) m) ∧
      schmidtMeasure (tensorPow (proj ψ) m) ≤ m * schmidtMeasure (proj ψ) := by
  have hθunit : IsUnitVec (powVec ψ m) := isUnitVec_powVec ψ hψ m
  have hge : schmidtMeasurePure (powVec ψ m) ≤ schmidtMeasure (groupedKron (tensorPow σ n) (proj (powVec ψ m))) :=
    schmidtMeasure_groupedKron_tensorPow_sep_ge hσ (powVec ψ m) hθunit n
  rw [proj_powVec] at hge
  have hEq : schmidtMeasure (tensorPow (proj ψ) m) = schmidtMeasurePure (powVec ψ m) := by
    rw [← proj_powVec ψ m, schmidtMeasure_proj _ hθunit]
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · have h1 := schmidtMeasure_groupedKron_le (tensorPow σ n) (tensorPow (proj ψ) m)
        (isDensity_tensorPow_of_separable hσ n) (by rw [← proj_powVec ψ m]; exact isDensity_proj _ hθunit)
      rw [schmidtMeasure_tensorPow_of_separable hσ n, zero_add] at h1
      exact h1
    · rw [hEq]; exact hge
  · exact schmidtMeasure_tensorPow_proj_le ψ hψ m

open scoped TensorProduct Kronecker in
theorem rank_kronecker_mul {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]
    (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  have hA : Matrix.toLin (Pi.basisFun ℂ b) (Pi.basisFun ℂ a) A = Matrix.toLin' A := by
    apply LinearMap.ext_on (s := Set.range ⇑(Pi.basisFun ℂ b)) (Pi.basisFun ℂ b).span_eq
    rintro _ ⟨i, rfl⟩
    rw [Matrix.toLin'_apply', Matrix.toLin_self]
    funext x
    simp [Pi.basisFun_apply, Matrix.mulVec, Pi.single_apply]
  have hB : Matrix.toLin (Pi.basisFun ℂ d) (Pi.basisFun ℂ c) B = Matrix.toLin' B := by
    apply LinearMap.ext_on (s := Set.range ⇑(Pi.basisFun ℂ d)) (Pi.basisFun ℂ d).span_eq
    rintro _ ⟨i, rfl⟩
    rw [Matrix.toLin'_apply', Matrix.toLin_self]
    funext x
    simp [Pi.basisFun_apply, Matrix.mulVec, Pi.single_apply]
  have hrankA : A.rank = Module.finrank ℂ (LinearMap.range (Matrix.toLin' A)) := by
    rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ a) (Pi.basisFun ℂ b), hA]
  have hrankB : B.rank = Module.finrank ℂ (LinearMap.range (Matrix.toLin' B)) := by
    rw [Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun ℂ c) (Pi.basisFun ℂ d), hB]
  have hmapInj : Function.Injective (TensorProduct.mapIncl (LinearMap.range (Matrix.toLin' A)) (LinearMap.range (Matrix.toLin' B))) := by
    haveI : Module.Flat ℂ (LinearMap.range (Matrix.toLin' A)) := Module.Flat.of_free
    haveI : Module.Flat ℂ (LinearMap.range (Matrix.toLin' B)) := Module.Flat.of_free
    have h1 : Function.Injective (LinearMap.rTensor (LinearMap.range (Matrix.toLin' B)) (LinearMap.range (Matrix.toLin' A)).subtype) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective
    have h2 : Function.Injective (LinearMap.lTensor (a → ℂ) (LinearMap.range (Matrix.toLin' B)).subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.coe_injective
    have heq : (TensorProduct.mapIncl (LinearMap.range (Matrix.toLin' A)) (LinearMap.range (Matrix.toLin' B)))
        = (LinearMap.lTensor (a → ℂ) (LinearMap.range (Matrix.toLin' B)).subtype).comp (LinearMap.rTensor (LinearMap.range (Matrix.toLin' B)) (LinearMap.range (Matrix.toLin' A)).subtype) := by
      ext x y
      simp [TensorProduct.mapIncl, TensorProduct.map_tmul]
    rw [heq]
    exact h2.comp h1
  have htensorRank : (A ⊗ₖ B).rank
      = Module.finrank ℂ (LinearMap.range (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B))) := by
    rw [Matrix.rank_eq_finrank_range_toLin (A ⊗ₖ B)
      ((Pi.basisFun ℂ a).tensorProduct (Pi.basisFun ℂ c)) ((Pi.basisFun ℂ b).tensorProduct (Pi.basisFun ℂ d)),
      Matrix.toLin_kronecker (Pi.basisFun ℂ b) (Pi.basisFun ℂ d) (Pi.basisFun ℂ a) (Pi.basisFun ℂ c) A B, hA, hB]
  rw [htensorRank, TensorProduct.range_map, ← TensorProduct.range_mapIncl]
  have hinjfin : Module.finrank ℂ ↥(TensorProduct.mapIncl (LinearMap.range (Matrix.toLin' A)) (LinearMap.range (Matrix.toLin' B))).range
      = Module.finrank ℂ (↥(LinearMap.range (Matrix.toLin' A)) ⊗[ℂ] ↥(LinearMap.range (Matrix.toLin' B))) :=
    LinearMap.finrank_range_of_inj hmapInj
  rw [hinjfin, Module.finrank_tensorProduct, ← hrankA, ← hrankB]

/-- Flattening of a two-party vector to a matrix. Index types are `ι' 0`, `ι' 1` for `ι' : Fin 2 → Type*`. -/
def flat2 {ι' : Fin 2 → Type*} (ψ : Vec ι') : Matrix (ι' 0) (ι' 1) ℂ :=
  fun a b => ψ ((piFinTwoEquiv ι').symm (a, b))

theorem flat2_productVec {ι' : Fin 2 → Type*} (φ : (k : Fin 2) → ι' k → ℂ) :
    flat2 (productVec φ) = fun a b => φ 0 a * φ 1 b := by
  funext a b
  simp [flat2, productVec, Fin.prod_univ_two, piFinTwoEquiv]

theorem tensorRank_eq_flat2_rank {ι' : Fin 2 → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ : Vec ι') :
    tensorRank ψ = (flat2 ψ).rank := by
  classical
  apply le_antisymm
  · -- tensorRank ≤ rank: basis of column span
    set S := Submodule.span ℂ (Set.range (flat2 ψ).col) with hSdef
    have hfin : Module.finrank ℂ S = (flat2 ψ).rank := (Matrix.rank_eq_finrank_span_cols (flat2 ψ)).symm
    let b := Module.finBasisOfFinrankEq ℂ S hfin
    -- each column in S, expand
    have hmem : ∀ j, (flat2 ψ).col j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
    have hexpand : ∀ j, ∃ c : Fin (flat2 ψ).rank → ℂ, (flat2 ψ).col j = ∑ i, c i • (b i : ι' 0 → ℂ) := by
      intro j
      have h := congrArg Subtype.val (Module.Basis.sum_repr b ⟨(flat2 ψ).col j, hmem j⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      refine ⟨fun i => b.repr ⟨(flat2 ψ).col j, hmem j⟩ i, ?_⟩
      exact h.symm
    choose coeff hcoeff using hexpand
    have hdecomp : HasProductDecomp ψ (flat2 ψ).rank := by
      refine ⟨fun _ => 1, fun i => Fin.cons (b i : ι' 0 → ℂ) (Fin.cons (fun b1 => coeff b1 i) finZeroElim), ?_⟩
      funext x
      have hx : x = (piFinTwoEquiv ι').symm (x 0, x 1) := by
        funext k
        fin_cases k
        · rfl
        · rfl
      conv_lhs => rw [hx]
      have hcol : (flat2 ψ) (x 0) (x 1) = ∑ i, coeff (x 1) i * (b i : ι' 0 → ℂ) (x 0) := by
        have h := congrFun (hcoeff (x 1)) (x 0)
        simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
        rw [h]
      show (flat2 ψ) (x 0) (x 1) = _
      rw [hcol]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec, Fin.prod_univ_two]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.cons_zero, Fin.cons_one, Matrix.head_cons]
      ring
    exact Nat.sInf_le hdecomp
  · -- rank ≤ tensorRank: decomp gives cols in span of R vectors
    have hmem : HasProductDecomp ψ (tensorRank ψ) := by
      have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι'), hasProductDecomp_card ψ⟩
      exact Nat.sInf_mem hne
    obtain ⟨α, φ, hφ⟩ := hmem
    rw [Matrix.rank_eq_finrank_span_cols]
    have hspan_le : Submodule.span ℂ (Set.range (flat2 ψ).col)
        ≤ Submodule.span ℂ (Set.range (fun i => φ i 0)) := by
      rw [Submodule.span_le]
      intro v hv
      obtain ⟨j, rfl⟩ := hv
      have hψeq : ∀ a b, (flat2 ψ) a b = ∑ i, α i * (φ i 0 a * φ i 1 b) := by
        intro a b
        have h := congrFun hφ ((piFinTwoEquiv ι').symm (a, b))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
        show ψ ((piFinTwoEquiv ι').symm (a, b)) = _
        rw [h]
        rfl
      have hcol_eq : (flat2 ψ).col j = ∑ i, (α i * φ i 1 j) • (φ i 0) := by
        funext a
        simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hψeq a j]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hcol_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (flat2 ψ).col))
        ≤ Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (fun i => φ i 0))) :=
          Submodule.finrank_mono hspan_le
      _ ≤ Fintype.card (Fin (tensorRank ψ)) := by
          have := finrank_span_le_card (R := ℂ) (Set.range (fun i => φ i 0))
          refine this.trans ?_
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      _ = tensorRank ψ := Fintype.card_fin _

open scoped Kronecker in
theorem flat2_combineVec {ι' : Fin 2 → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    {ι'' : Fin 2 → Type*} [∀ k, Fintype (ι'' k)] [∀ k, DecidableEq (ι'' k)]
    (ψ : Vec ι') (ψ' : Vec ι'') :
    (flat2 (combineVec ψ ψ')).rank = (flat2 ψ).rank * (flat2 ψ').rank := by
  classical
  -- flat2 combine = kronecker of flats up to equiv of index types
  have hkron : flat2 (combineVec ψ ψ') = (flat2 ψ) ⊗ₖ (flat2 ψ') := by
    funext a b
    simp only [flat2, kroneckerMap_apply]
    show combineVec ψ ψ' ((piFinTwoEquiv _).symm (a, b)) = ψ ((piFinTwoEquiv _).symm (a.1, b.1)) * ψ' ((piFinTwoEquiv _).symm (a.2, b.2))
    simp only [combineVec]
    congr 1
    · congr 1
      funext k
      fin_cases k <;> rfl
    · congr 1
      funext k
      fin_cases k <;> rfl
  rw [hkron, rank_kronecker_mul]


open scoped Kronecker in
theorem flat2_powVec_rank {ι' : Fin 2 → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ : Vec ι') (n : ℕ) :
    (flat2 (powVec ψ n)).rank = ((flat2 ψ).rank) ^ n := by
  classical
  induction n with
  | zero =>
    have h1 : flat2 (powVec ψ 0) = (1 : Matrix Unit Unit ℂ).submatrix (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) := by
      funext a b
      simp [flat2, powVec]
    rw [h1, Matrix.rank_submatrix _ _ _, Matrix.rank_one]
    simp
  | succ n ih =>
    let e0 : (Fin n → ι' 0) × ι' 0 ≃ (Fin (n+1) → ι' 0) :=
      { toFun := fun p => Fin.cons p.2 p.1
        invFun := fun f => (fun i => f i.succ, f 0)
        left_inv := fun p => by ext <;> simp [Fin.cons_zero, Fin.cons_succ]
        right_inv := fun f => by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp [Fin.cons_zero]
          · intro i; simp [Fin.cons_succ] }
    let e1 : (Fin n → ι' 1) × ι' 1 ≃ (Fin (n+1) → ι' 1) :=
      { toFun := fun p => Fin.cons p.2 p.1
        invFun := fun f => (fun i => f i.succ, f 0)
        left_inv := fun p => by ext <;> simp [Fin.cons_zero, Fin.cons_succ]
        right_inv := fun f => by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp [Fin.cons_zero]
          · intro i; simp [Fin.cons_succ] }
    have hmat : flat2 (powVec ψ (n+1))
        = (((flat2 (powVec ψ n)) ⊗ₖ (flat2 ψ)).submatrix (⇑e0.symm) (⇑e1.symm)) := by
      funext A B
      simp only [flat2, powVec, Matrix.submatrix_apply, kroneckerMap_apply, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_succ, mul_comm]
      congr 1
      · congr 1
        funext c
        congr 1
        funext k
        fin_cases k <;> rfl
      · congr 1
        funext k
        fin_cases k <;> rfl
    rw [hmat, Matrix.rank_submatrix _ e0.symm e1.symm, rank_kronecker_mul, ih, pow_succ]


theorem tensorRank_pos_of_ne_zero {ψ : Vec ι} (hψ : ψ ≠ 0) : 1 ≤ tensorRank ψ := by
  by_contra h
  push Not at h
  have h0 : tensorRank ψ = 0 := by omega
  have hmem : HasProductDecomp ψ 0 := by
    have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card ψ⟩
    have h2 := Nat.sInf_mem hne
    unfold tensorRank at h0
    rw [h0] at h2
    exact h2
  obtain ⟨α, φ, hφ⟩ := hmem
  apply hψ
  rw [hφ]
  simp

theorem tensorRank_combineVec_eq_two {ι' : Fin 2 → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    {ι'' : Fin 2 → Type*} [∀ k, Fintype (ι'' k)] [∀ k, DecidableEq (ι'' k)]
    (ψ : Vec ι') (ψ' : Vec ι'') :
    tensorRank (combineVec ψ ψ') = tensorRank ψ * tensorRank ψ' := by
  rw [tensorRank_eq_flat2_rank (combineVec ψ ψ'), tensorRank_eq_flat2_rank ψ, tensorRank_eq_flat2_rank ψ', flat2_combineVec]

theorem tensorRank_powVec_eq_two {ι' : Fin 2 → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ : Vec ι') (n : ℕ) :
    tensorRank (powVec ψ n) = (tensorRank ψ) ^ n := by
  rw [tensorRank_eq_flat2_rank (powVec ψ n), tensorRank_eq_flat2_rank ψ, flat2_powVec_rank]

theorem schmidtMeasurePure_eq_two_combine {ι' : Fin 2 → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    {ι'' : Fin 2 → Type*} [∀ k, Fintype (ι'' k)] [∀ k, DecidableEq (ι'' k)]
    {ψ : Vec ι'} {ψ' : Vec ι''} (h1 : IsUnitVec ψ) (h2 : IsUnitVec ψ') :
    schmidtMeasurePure (combineVec ψ ψ') = schmidtMeasurePure ψ + schmidtMeasurePure ψ' := by
  have hp1 : (0:ℝ) < (tensorRank ψ : ℝ) := by
    exact_mod_cast tensorRank_pos_of_ne_zero (vec_ne_zero_of_unit ψ h1)
  have hp2 : (0:ℝ) < (tensorRank ψ' : ℝ) := by
    exact_mod_cast tensorRank_pos_of_ne_zero (vec_ne_zero_of_unit ψ' h2)
  unfold schmidtMeasurePure
  rw [tensorRank_combineVec_eq_two, Nat.cast_mul, Real.logb_mul hp1.ne' hp2.ne']

theorem schmidtMeasurePure_powVec_eq_two {ι' : Fin 2 → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    {ψ : Vec ι'} (h1 : IsUnitVec ψ) (n : ℕ) :
    schmidtMeasurePure (powVec ψ n) = n * schmidtMeasurePure ψ := by
  have hp1 : (0:ℝ) < (tensorRank ψ : ℝ) := by
    exact_mod_cast tensorRank_pos_of_ne_zero (vec_ne_zero_of_unit ψ h1)
  unfold schmidtMeasurePure
  rw [tensorRank_powVec_eq_two, Nat.cast_pow, Real.logb_pow]

theorem schmidtMeasurePure_eq_zero_of_Nlt2 {N : ℕ} (hN : N ≤ 1) {ι' : Fin N → Type*}
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)] {ψ : Vec ι'} (hψ : IsUnitVec ψ) :
    schmidtMeasurePure ψ = 0 := by
  classical
  have hle : tensorRank ψ ≤ 1 := by
    have hdecomp : HasProductDecomp ψ 1 := by
      interval_cases N
      · -- N = 0: ψ constant
        have hconst : ∀ x y : Config ι', ψ x = ψ y := by
          intro x y
          congr 1
          funext k
          exact (Fin.elim0 k)
        obtain ⟨x0⟩ : Nonempty (Config ι') := by
          exact ⟨fun k => Fin.elim0 k⟩
        refine ⟨fun _ => ψ x0, fun _ k _ => 1, ?_⟩
        funext x
        simp [productVec, hconst x x0]
      · -- N = 1: ψ = productVec
        refine ⟨fun _ => 1, fun _ => Fin.cons (fun y => ψ (Fin.cons y finZeroElim)) finZeroElim, ?_⟩
        funext x
        simp [productVec]
        congr 1
        funext j
        have hj : j = 0 := by fin_cases j <;> rfl
        rw [hj]
        rfl
    exact Nat.sInf_le hdecomp
  have hpos : 1 ≤ tensorRank ψ := tensorRank_pos_of_ne_zero (vec_ne_zero_of_unit ψ hψ)
  have h1 : tensorRank ψ = 1 := by omega
  show Real.logb 2 (tensorRank ψ : ℝ) = 0
  rw [h1]
  simp

theorem lemma_2_19_proved {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (ψ₁ : Vec ι) (ψ₂ : Vec ι') (h₁ : IsUnitVec ψ₁) (h₂ : IsUnitVec ψ₂) (n m : ℕ) :
    schmidtMeasure (groupedKron (tensorPow (proj ψ₁) n) (tensorPow (proj ψ₂) m)) ≤
        n * schmidtMeasure (proj ψ₁) + m * schmidtMeasure (proj ψ₂) ∧
      (N ≤ 2 →
        schmidtMeasure (groupedKron (tensorPow (proj ψ₁) n) (tensorPow (proj ψ₂) m)) =
          n * schmidtMeasure (proj ψ₁) + m * schmidtMeasure (proj ψ₂)) := by
  refine ⟨lemma_2_19_ineq ψ₁ ψ₂ h₁ h₂ n m, fun hN => ?_⟩
  have hgroup : groupedKron (tensorPow (proj ψ₁) n) (tensorPow (proj ψ₂) m)
      = proj (combineVec (powVec ψ₁ n) (powVec ψ₂ m)) := by
    rw [← proj_powVec ψ₁ n, ← proj_powVec ψ₂ m, groupedKron_proj_combine]
  rw [hgroup, schmidtMeasure_proj _ (isUnitVec_combineVec (isUnitVec_powVec ψ₁ h₁ n) (isUnitVec_powVec ψ₂ h₂ m)),
    schmidtMeasure_proj ψ₁ h₁, schmidtMeasure_proj ψ₂ h₂]
  interval_cases N
  · have e1 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (0:ℕ) ≤ 1 by norm_num) (ψ := powVec ψ₁ n) (isUnitVec_powVec ψ₁ h₁ n)
    have e2 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (0:ℕ) ≤ 1 by norm_num) (ψ := powVec ψ₂ m) (isUnitVec_powVec ψ₂ h₂ m)
    have e3 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (0:ℕ) ≤ 1 by norm_num) h₁
    have e4 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (0:ℕ) ≤ 1 by norm_num) h₂
    have ec := schmidtMeasurePure_eq_zero_of_Nlt2 (show (0:ℕ) ≤ 1 by norm_num) (isUnitVec_combineVec (isUnitVec_powVec ψ₁ h₁ n) (isUnitVec_powVec ψ₂ h₂ m))
    rw [ec, e3, e4]; simp
  · have e3 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (1:ℕ) ≤ 1 by norm_num) h₁
    have e4 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (1:ℕ) ≤ 1 by norm_num) h₂
    have ec := schmidtMeasurePure_eq_zero_of_Nlt2 (show (1:ℕ) ≤ 1 by norm_num) (isUnitVec_combineVec (isUnitVec_powVec ψ₁ h₁ n) (isUnitVec_powVec ψ₂ h₂ m))
    rw [ec, e3, e4]; simp
  · rw [schmidtMeasurePure_eq_two_combine (isUnitVec_powVec ψ₁ h₁ n) (isUnitVec_powVec ψ₂ h₂ m),
      schmidtMeasurePure_powVec_eq_two h₁ n, schmidtMeasurePure_powVec_eq_two h₂ m]

theorem lemma_2_20_proved {ι' : Fin N → Type*} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : Op ι) (hσ : IsFullySeparable σ) (ψ : Vec ι') (hψ : IsUnitVec ψ) (n m : ℕ) :
    schmidtMeasure (groupedKron (tensorPow σ n) (tensorPow (proj ψ) m)) =
        schmidtMeasure (tensorPow (proj ψ) m) ∧
      schmidtMeasure (tensorPow (proj ψ) m) ≤ m * schmidtMeasure (proj ψ) ∧
      (N ≤ 2 →
        schmidtMeasure (groupedKron (tensorPow σ n) (tensorPow (proj ψ) m)) =
          m * schmidtMeasure (proj ψ)) := by
  obtain ⟨hEq, hle⟩ := lemma_2_20_parts σ hσ ψ hψ n m
  refine ⟨hEq, hle, fun hN => ?_⟩
  rw [hEq]
  interval_cases N
  · have e1 : schmidtMeasurePure (powVec ψ m) = 0 :=
      schmidtMeasurePure_eq_zero_of_Nlt2 (show (0:ℕ) ≤ 1 by norm_num) (isUnitVec_powVec ψ hψ m)
    have e3 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (0:ℕ) ≤ 1 by norm_num) hψ
    rw [← proj_powVec ψ m, schmidtMeasure_proj _ (isUnitVec_powVec ψ hψ m), schmidtMeasure_proj ψ hψ, e1, e3]; simp
  · have e1 : schmidtMeasurePure (powVec ψ m) = 0 :=
      schmidtMeasurePure_eq_zero_of_Nlt2 (show (1:ℕ) ≤ 1 by norm_num) (isUnitVec_powVec ψ hψ m)
    have e3 := schmidtMeasurePure_eq_zero_of_Nlt2 (show (1:ℕ) ≤ 1 by norm_num) hψ
    rw [← proj_powVec ψ m, schmidtMeasure_proj _ (isUnitVec_powVec ψ hψ m), schmidtMeasure_proj ψ hψ, e1, e3]; simp
  · rw [← proj_powVec ψ m, schmidtMeasure_proj _ (isUnitVec_powVec ψ hψ m), schmidtMeasure_proj ψ hψ,
      schmidtMeasurePure_powVec_eq_two hψ m]

end EisertEntQIT.SchmidtMeasure


theorem solution {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : EisertEntQIT.SchmidtMeasure.Op ι) (hσ : EisertEntQIT.SchmidtMeasure.IsFullySeparable σ)
    (ψ : EisertEntQIT.SchmidtMeasure.Vec ι') (hψ : EisertEntQIT.SchmidtMeasure.IsUnitVec ψ) (n m : ℕ) :
    EisertEntQIT.SchmidtMeasure.schmidtMeasure (EisertEntQIT.SchmidtMeasure.groupedKron (EisertEntQIT.SchmidtMeasure.tensorPow σ n) (EisertEntQIT.SchmidtMeasure.tensorPow (EisertEntQIT.SchmidtMeasure.proj ψ) m)) =
        EisertEntQIT.SchmidtMeasure.schmidtMeasure (EisertEntQIT.SchmidtMeasure.tensorPow (EisertEntQIT.SchmidtMeasure.proj ψ) m) ∧
      EisertEntQIT.SchmidtMeasure.schmidtMeasure (EisertEntQIT.SchmidtMeasure.tensorPow (EisertEntQIT.SchmidtMeasure.proj ψ) m) ≤ m * EisertEntQIT.SchmidtMeasure.schmidtMeasure (EisertEntQIT.SchmidtMeasure.proj ψ) ∧
      (N ≤ 2 →
        EisertEntQIT.SchmidtMeasure.schmidtMeasure (EisertEntQIT.SchmidtMeasure.groupedKron (EisertEntQIT.SchmidtMeasure.tensorPow σ n) (EisertEntQIT.SchmidtMeasure.tensorPow (EisertEntQIT.SchmidtMeasure.proj ψ) m)) =
          m * EisertEntQIT.SchmidtMeasure.schmidtMeasure (EisertEntQIT.SchmidtMeasure.proj ψ)) :=
  EisertEntQIT.SchmidtMeasure.lemma_2_20_proved σ hσ ψ hψ n m
