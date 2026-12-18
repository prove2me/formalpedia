-- Prove2me | solution 1 for FTOneShotEnt.lemma_5_1_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:41:15.276017+00:00
-- url     : https://prove2.me/submissions/fbfb5116-f197-4a22-8027-d8ddff2dc6af

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
import Theorems.hex_5a.hex_24.Thm_FTOneShotEnt_lemma_2_4_2
import Theorems.hex_e3.hex_49.Thm_FTOneShotEnt_claim_5_1_6
open MeasureTheory

open FTOneShotEnt

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CP

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Tensor products of single-qubit operators -/

theorem tensorOp_mul (A B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun v => A v * B v) := by
  ext i j
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorOp_smul (c : V → ℂ) (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp (fun v => c v • A v) = (∏ v, c v) • tensorOp A := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem conjTranspose_tensorOp (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun v => (A v)ᴴ) := by
  ext i j
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

theorem trace_tensorOp (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    trace (tensorOp A) = ∏ v, trace (A v) := by
  simp only [Matrix.trace, tensorOp, Matrix.diag, Matrix.of_apply]
  rw [Fintype.prod_sum]

/-! ## Paulis -/

theorem pmat_I : (Pauli.I).mat = 1 := by
  simp [Pauli.mat, Pauli.I]

theorem trace_pmat_mul (P Q : Pauli) :
    trace ((P.mat)ᴴ * Q.mat) = if P = Q then 2 else 0 := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pauli.mat, matX, matZ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply] <;> norm_num

theorem trace_pmat (P : Pauli) : trace P.mat = if P = Pauli.I then 2 else 0 := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    simp [Pauli.mat, Pauli.I, matX, matZ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] <;>
    norm_num

theorem trace_pauliOp_mul (P Q : V → Pauli) :
    trace ((pauliOp P)ᴴ * pauliOp Q) = if P = Q then (2 : ℂ) ^ Fintype.card V else 0 := by
  unfold pauliOp
  rw [conjTranspose_tensorOp, tensorOp_mul, trace_tensorOp]
  simp only [trace_pmat_mul]
  rw [Finset.prod_ite_zero]
  by_cases h : P = Q
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext v; exact hh v (Finset.mem_univ v)

theorem pauliOp_unique {c c' : ℂ} {Q Q' : V → Pauli} (hc : c ≠ 0)
    (h : c • pauliOp Q = c' • pauliOp Q') : Q = Q' := by
  by_contra hne
  have h1 := congrArg (fun M => trace ((pauliOp Q)ᴴ * M)) h
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_pos rfl, if_neg hne,
    smul_zero, smul_eq_mul] at h1
  have : (2 : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ two_ne_zero
  exact hc (by simpa [this] using h1)

theorem pmat_unique {c : ℂ} {Q : Pauli} (h : (1 : Matrix (Fin 2) (Fin 2) ℂ) = c • Q.mat) :
    Q = Pauli.I := by
  by_contra hne
  have h1 := congrArg trace h
  rw [Matrix.trace_smul, trace_pmat, if_neg hne, smul_zero] at h1
  simp [Matrix.trace, Fin.sum_univ_two] at h1
  try norm_num at h1

theorem pmat_ne_zero (P : Pauli) : P.mat ≠ 0 := by
  intro h
  have := trace_pmat_mul P P
  rw [h, Matrix.mul_zero, Matrix.trace_zero, if_pos rfl] at this
  norm_num at this

/-! ## Conjugation by a single-qubit gate -/

theorem conj_onQubit (q : V) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsClifford1 U) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q₀ : Pauli,
      onQubit q U * pauliOp P * (onQubit q U)ᴴ = c • pauliOp (Function.update P q Q₀) ∧
      (P q = Pauli.I → Q₀ = Pauli.I) := by
  obtain ⟨Q₀, c, hc⟩ := hU.2 (P q)
  have hUu : Uᴴ * U = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hUu' : U * Uᴴ = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    have : (P q).mat = Uᴴ * (U * (P q).mat * Uᴴ) * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUu, Matrix.one_mul, Matrix.mul_assoc, hUu,
        Matrix.mul_one]
    rw [hc, Matrix.mul_zero, Matrix.zero_mul] at this
    exact pmat_ne_zero _ this
  refine ⟨c, hc0, Q₀, ?_, ?_⟩
  · unfold onQubit pauliOp
    rw [conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul]
    have : (fun v => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v * (P v).mat *
        (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v)ᴴ) =
        fun v => (if v = q then c else 1) • (Function.update P q Q₀ v).mat := by
      funext v
      by_cases hv : v = q
      · subst hv; simp [hc]
      · simp [Function.update_of_ne hv, hv]
    rw [this, tensorOp_smul, Finset.prod_ite_eq' Finset.univ q, if_pos (Finset.mem_univ _)]
  · intro hP
    rw [hP, pmat_I, Matrix.mul_one, hUu'] at hc
    exact pmat_unique hc

/-! ## Two-site operators -/

/-- an operator of the form `M ⊗ (⊗_{v ∉ {q₁,q₂}} G v)` -/
def TS (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (G : V → Matrix (Fin 2) (Fin 2) ℂ) :
    Op V :=
  Matrix.of fun i j => M (i q₁, i q₂) (j q₁, j q₂) *
    ∏ v, (if v = q₁ ∨ v = q₂ then 1 else G v (i v) (j v))

theorem prod_split {q₁ q₂ : V} (hq : q₁ ≠ q₂) (h : V → ℂ) :
    ∏ v, h v = h q₁ * h q₂ * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  have hpair : Finset.univ.filter (fun v => v = q₁ ∨ v = q₂) = {q₁, q₂} := by
    ext v; simp
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v = q₁ ∨ v = q₂), hpair,
    Finset.prod_pair hq]

theorem onPair_eq_TS (q₁ q₂ : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    onPair q₁ q₂ U = TS q₁ q₂ U (fun _ => 1) := by
  ext i j
  simp [onPair, TS, Matrix.one_apply]

theorem pauliOp_eq_TS {q₁ q₂ : V} (hq : q₁ ≠ q₂) (P : V → Pauli) :
    pauliOp P = TS q₁ q₂ (Matrix.kroneckerMap (· * ·) (P q₁).mat (P q₂).mat) (fun v => (P v).mat) := by
  ext i j
  simp only [pauliOp, tensorOp, TS, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [prod_split hq]

theorem TS_conjTranspose (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (TS q₁ q₂ M G)ᴴ = TS q₁ q₂ Mᴴ (fun v => (G v)ᴴ) := by
  ext i j
  simp only [TS, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem TS_smul (q₁ q₂ : V) (c : ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G : V → Matrix (Fin 2) (Fin 2) ℂ) : TS q₁ q₂ (c • M) G = c • TS q₁ q₂ M G := by
  ext i j
  simp [TS, mul_assoc]

theorem TS_congr (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G G' : V → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ v, v ≠ q₁ → v ≠ q₂ → G v = G' v) :
    TS q₁ q₂ M G = TS q₁ q₂ M G' := by
  ext i j
  simp only [TS, Matrix.of_apply]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · push Not at hv; rw [h v hv.1 hv.2]

theorem sum_split {q₁ q₂ : V} (hq : q₁ ≠ q₂) (f : Fin 2 × Fin 2 → ℂ) (h : V → Fin 2 → ℂ) :
    ∑ j : V → Fin 2, f (j q₁, j q₂) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v (j v)) =
      (∑ ab, f ab) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else ∑ c, h v c) := by
  have key : ∀ j : V → Fin 2, f (j q₁, j q₂) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v (j v)) =
      ∑ ab : Fin 2 × Fin 2, f ab * ∏ v, (if v = q₁ then (if j v = ab.1 then 1 else 0)
        else if v = q₂ then (if j v = ab.2 then 1 else 0) else h v (j v)) := by
    intro j
    rw [Finset.sum_eq_single (j q₁, j q₂)]
    · congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases h1 : v = q₁
      · subst h1; simp
      · by_cases h2 : v = q₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    · intro ab _ hab
      apply mul_eq_zero_of_right
      by_cases ha : j q₁ = ab.1
      · have hb : j q₂ ≠ ab.2 := by
          intro hb; apply hab; ext <;> simp [ha, hb]
        apply Finset.prod_eq_zero (Finset.mem_univ q₂)
        simp [hq.symm, hb]
      · apply Finset.prod_eq_zero (Finset.mem_univ q₁)
        simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun v c => if v = q₁ then (if c = ab.1 then (1 : ℂ) else 0)
    else if v = q₂ then (if c = ab.2 then 1 else 0) else h v c)]
  congr 1
  rw [prod_split hq]
  simp only [if_pos rfl, hq.symm, if_false, if_true, Finset.sum_ite_eq', Finset.mem_univ, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h1 : v = q₁
  · simp [h1]
  · by_cases h2 : v = q₂
    · simp [h2]
    · simp [h1, h2]

theorem TS_mul {q₁ q₂ : V} (hq : q₁ ≠ q₂) (M M' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G G' : V → Matrix (Fin 2) (Fin 2) ℂ) :
    TS q₁ q₂ M G * TS q₁ q₂ M' G' = TS q₁ q₂ (M * M') (fun v => G v * G' v) := by
  ext i k
  simp only [TS, Matrix.mul_apply, Matrix.of_apply]
  have e : ∀ j : V → Fin 2,
      M (i q₁, i q₂) (j q₁, j q₂) * (∏ v, if v = q₁ ∨ v = q₂ then 1 else G v (i v) (j v)) *
      (M' (j q₁, j q₂) (k q₁, k q₂) * ∏ v, if v = q₁ ∨ v = q₂ then 1 else G' v (j v) (k v)) =
      (fun ab => M (i q₁, i q₂) ab * M' ab (k q₁, k q₂)) (j q₁, j q₂) *
        ∏ v, (if v = q₁ ∨ v = q₂ then 1 else
          (fun v c => G v (i v) c * G' v c (k v)) v (j v)) := by
    intro j
    simp only
    rw [show (∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G v (i v) (j v) * G' v (j v) (k v)) =
      (∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G v (i v) (j v)) *
      ∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G' v (j v) (k v) by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        split_ifs <;> simp]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, sum_split hq (fun ab => M (i q₁, i q₂) ab * M' ab (k q₁, k q₂))
    (fun v c => G v (i v) c * G' v c (k v))]

theorem kron_ne_zero (P Q : Pauli) : Matrix.kroneckerMap (· * ·) P.mat Q.mat ≠ 0 := by
  intro h
  have h1 := congrArg (fun M => trace ((Matrix.kroneckerMap (· * ·) P.mat Q.mat)ᴴ * M)) h
  simp only [Matrix.mul_zero, Matrix.trace_zero] at h1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    trace_pmat_mul, trace_pmat_mul, if_pos rfl, if_pos rfl] at h1
  norm_num at h1

theorem conj_onPair {q₁ q₂ : V} (hq : q₁ ≠ q₂) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : IsClifford2 U) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ P' Q' : Pauli,
      onPair q₁ q₂ U * pauliOp P * (onPair q₁ q₂ U)ᴴ =
        c • pauliOp (Function.update (Function.update P q₁ P') q₂ Q') ∧
      (P q₁ = Pauli.I → P q₂ = Pauli.I → P' = Pauli.I ∧ Q' = Pauli.I) := by
  obtain ⟨P', Q', c, hc⟩ := hU.2 (P q₁) (P q₂)
  have hUu : Uᴴ * U = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hUu' : U * Uᴴ = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    set K := Matrix.kroneckerMap (· * ·) (P q₁).mat (P q₂).mat
    have : K = Uᴴ * (U * K * Uᴴ) * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUu, Matrix.one_mul, Matrix.mul_assoc, hUu,
        Matrix.mul_one]
    rw [hc, Matrix.mul_zero, Matrix.zero_mul] at this
    exact kron_ne_zero _ _ this
  refine ⟨c, hc0, P', Q', ?_, ?_⟩
  · rw [onPair_eq_TS, TS_conjTranspose, pauliOp_eq_TS hq P, TS_mul hq, TS_mul hq, hc, TS_smul,
      pauliOp_eq_TS hq]
    congr 1
    have e1 : Function.update (Function.update P q₁ P') q₂ Q' q₁ = P' := by
      rw [Function.update_of_ne hq, Function.update_self]
    have e2 : Function.update (Function.update P q₁ P') q₂ Q' q₂ = Q' := by
      rw [Function.update_self]
    rw [e1, e2]
    apply TS_congr
    intro v h1 h2
    simp [Function.update_of_ne h1, Function.update_of_ne h2]
  · intro h1 h2
    rw [h1, h2, pmat_I, Matrix.one_kronecker_one, Matrix.mul_one, hUu'] at hc
    have ht := congrArg trace hc
    rw [Matrix.trace_smul, Matrix.trace_kronecker, trace_pmat, trace_pmat] at ht
    have h4 : trace (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 4 := by
      simp [Matrix.trace_one]; try norm_num
    rw [h4] at ht
    constructor
    · by_contra hne; rw [if_neg hne] at ht; simp at ht
    · by_contra hne; rw [if_neg hne] at ht; simp at ht

/-- the record and resets used by `unitaryAfter` -/
abbrev z0 : Record := fun _ => 0
abbrev y0 : V → Fin 2 := fun _ => 0

def WFg (g : Gate V) : Prop := g.IsCliffordUnitaryGate ∧ ∀ q₁ q₂ U, g = Gate.u2 q₁ q₂ U → q₁ ≠ q₂

theorem conj_gate (g : Gate V) (hg : WFg g) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      Gate.kraus z0 y0 g * pauliOp P * (Gate.kraus z0 y0 g)ᴴ = c • pauliOp Q ∧
      (∀ v, v ∉ g.support → Q v = P v) ∧
      ((∀ u ∈ g.support, P u = Pauli.I) → ∀ u ∈ g.support, Q u = Pauli.I) := by
  obtain ⟨hc, hw⟩ := hg
  cases g with
  | idle q =>
    refine ⟨1, one_ne_zero, P, ?_, fun v _ => rfl, fun h => h⟩
    simp [Gate.kraus]
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | u1 q U =>
    obtain ⟨c, hc0, Q₀, h1, h2⟩ := conj_onQubit q U hc P
    refine ⟨c, hc0, Function.update P q Q₀, h1, ?_, ?_⟩
    · intro v hv
      simp only [Gate.support, Finset.mem_singleton] at hv
      rw [Function.update_of_ne hv]
    · intro hP u hu
      simp only [Gate.support, Finset.mem_singleton] at hu hP
      subst hu
      rw [Function.update_self]
      exact h2 (hP u rfl)
  | u2 q₁ q₂ U =>
    have hq := hw q₁ q₂ U rfl
    obtain ⟨c, hc0, P', Q', h1, h2⟩ := conj_onPair hq U hc P
    refine ⟨c, hc0, _, h1, ?_, ?_⟩
    · intro v hv
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [Function.update_of_ne hv.2, Function.update_of_ne hv.1]
    · intro hP u hu
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hu hP
      obtain ⟨e1, e2⟩ := h2 (hP q₁ (Or.inl rfl)) (hP q₂ (Or.inr rfl))
      rcases hu with rfl | rfl
      · rw [Function.update_of_ne hq, Function.update_self, e1]
      · rw [Function.update_self, e2]

theorem conj_list (gs : List (Gate V)) (hg : ∀ g ∈ gs, WFg g)
    (hdisj : gs.Pairwise (fun g h => Disjoint g.support h.support)) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      (gs.map (Gate.kraus z0 y0)).prod * pauliOp P * ((gs.map (Gate.kraus z0 y0)).prod)ᴴ =
        c • pauliOp Q ∧
      (∀ v, (∀ g ∈ gs, v ∉ g.support) → Q v = P v) ∧
      (∀ g ∈ gs, (∀ u ∈ g.support, P u = Pauli.I) → ∀ u ∈ g.support, Q u = Pauli.I) := by
  induction gs with
  | nil =>
    refine ⟨1, one_ne_zero, P, by simp, fun v _ => rfl, fun g hg => absurd hg (by simp)⟩
  | cons g rest ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨cr, hcr, Qr, hr1, hr2, hr3⟩ :=
      ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) hdisj.2
    obtain ⟨cg, hcg, Q, hg1, hg2, hg3⟩ := conj_gate g (hg g (List.mem_cons_self ..)) Qr
    refine ⟨cr * cg, mul_ne_zero hcr hcg, Q, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
      calc Gate.kraus z0 y0 g * (rest.map (Gate.kraus z0 y0)).prod * pauliOp P *
            (((rest.map (Gate.kraus z0 y0)).prod)ᴴ * (Gate.kraus z0 y0 g)ᴴ)
          = Gate.kraus z0 y0 g * ((rest.map (Gate.kraus z0 y0)).prod * pauliOp P *
            ((rest.map (Gate.kraus z0 y0)).prod)ᴴ) * (Gate.kraus z0 y0 g)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = cr • (Gate.kraus z0 y0 g * pauliOp Qr * (Gate.kraus z0 y0 g)ᴴ) := by
            rw [hr1, Matrix.mul_smul, Matrix.smul_mul]
        _ = (cr * cg) • pauliOp Q := by rw [hg1, smul_smul]
    · intro v hv
      rw [hg2 v (hv g (List.mem_cons_self ..)), hr2 v (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))]
    · intro g' hg' hP u hu
      rcases List.mem_cons.mp hg' with rfl | hg''
      · apply hg3 _ u hu
        intro u' hu'
        rw [hr2 u' (fun h hh hu'h => Finset.disjoint_left.mp (hdisj.1 h hh) hu' hu'h)]
        exact hP u' hu'
      · have hu' : u ∉ g.support := fun hug =>
          Finset.disjoint_left.mp (hdisj.1 g' hg'') hug hu
        rw [hg2 u hu']
        exact hr3 g' hg'' hP u hu

theorem conj_layer (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (hg : ∀ g ∈ L, WFg g)
    (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      layerKraus L z0 y0 * pauliOp P * (layerKraus L z0 y0)ᴴ = c • pauliOp Q ∧
      ∀ v, Q v ≠ Pauli.I → ∃ g ∈ L, v ∈ g.support ∧ ∃ u ∈ g.support, P u ≠ Pauli.I := by
  obtain ⟨c, hc, Q, h1, h2, h3⟩ := conj_list L hg hL.1 P
  refine ⟨c, hc, Q, h1, ?_⟩
  intro v hv
  obtain ⟨g, hgL, hvg⟩ := hL.2 v
  refine ⟨g, hgL, hvg, ?_⟩
  by_contra hcon
  push Not at hcon
  exact hv (h3 g hgL hcon v hvg)

/-! ## `conjPauli` and products of layers -/

theorem conjPauli_eq {U : Op V} {P Q : V → Pauli} {c : ℂ} (hc : c ≠ 0)
    (h : U * pauliOp P * Uᴴ = c • pauliOp Q) : conjPauli U P = Q := by
  have hex : ∃ Q : V → Pauli, ∃ c : ℂ, U * pauliOp P * Uᴴ = c • pauliOp Q := ⟨Q, c, h⟩
  unfold conjPauli
  rw [dif_pos hex]
  obtain ⟨c', hc'⟩ := hex.choose_spec
  exact (pauliOp_unique hc (h.symm.trans hc')).symm

/-- the product of the `j` layers after layer `s`, later layers to the left -/
noncomputable def Uprod (C : Circuit V) (s j : ℕ) : Op V :=
  ((List.range j).map fun i => layerKraus (C.layerAt (s + 1 + i)) z0 y0).reverse.prod

theorem Uprod_zero (C : Circuit V) (s : ℕ) : Uprod C s 0 = 1 := by simp [Uprod]

theorem Uprod_succ (C : Circuit V) (s j : ℕ) :
    Uprod C s (j + 1) = layerKraus (C.layerAt (s + 1 + j)) z0 y0 * Uprod C s j := by
  simp [Uprod, List.range_succ, List.map_append, List.reverse_append]

theorem filter_range (s n : ℕ) :
    (List.range (s + 1 + n)).filter (fun t => decide (s < t)) = (List.range n).map (fun i => s + 1 + i) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    rw [List.mem_range] at ht
    simp; omega
  | succ n ih =>
    rw [show s + 1 + (n + 1) = (s + 1 + n) + 1 by ring, List.range_succ, List.filter_append, ih,
      List.range_succ, List.map_append]
    simp; omega

theorem unitaryAfter_eq (C : Circuit V) (s k : ℕ) (hs : s + 1 + k = C.depth) :
    C.unitaryAfter s = Uprod C s k := by
  unfold Circuit.unitaryAfter Uprod
  rw [← hs, filter_range, List.map_map]
  rfl

noncomputable def iterConj (C : Circuit V) (s : ℕ) : ℕ → (V → Pauli) → (V → Pauli)
  | 0, P => P
  | j + 1, P => conjPauli (layerKraus (C.layerAt (s + 1 + j)) z0 y0) (iterConj C s j P)

theorem iterConj_spec (C : Circuit V) (s : ℕ) (P : V → Pauli) (j : ℕ)
    (hlay : ∀ i < j, Circuit.IsPartitionLayer (C.layerAt (s + 1 + i)) ∧
      ∀ g ∈ C.layerAt (s + 1 + i), WFg g) :
    ∃ c : ℂ, c ≠ 0 ∧ Uprod C s j * pauliOp P * (Uprod C s j)ᴴ = c • pauliOp (iterConj C s j P) := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by simp [Uprod_zero, iterConj]⟩
  | succ j ih =>
    obtain ⟨c, hc, h⟩ := ih (fun i hi => hlay i (by omega))
    obtain ⟨hL, hg⟩ := hlay j (by omega)
    obtain ⟨c', hc', Q, h1, _⟩ := conj_layer _ hL hg (iterConj C s j P)
    have hQ : iterConj C s (j + 1) P = Q := by
      simp only [iterConj]
      exact conjPauli_eq hc' h1
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    rw [hQ, Uprod_succ, Matrix.conjTranspose_mul]
    calc layerKraus (C.layerAt (s + 1 + j)) z0 y0 * Uprod C s j * pauliOp P *
          ((Uprod C s j)ᴴ * (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ)
        = layerKraus (C.layerAt (s + 1 + j)) z0 y0 * (Uprod C s j * pauliOp P * (Uprod C s j)ᴴ) *
          (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ := by simp only [Matrix.mul_assoc]
      _ = c • (layerKraus (C.layerAt (s + 1 + j)) z0 y0 * pauliOp (iterConj C s j P) *
          (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ) := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul]
      _ = (c * c') • pauliOp Q := by rw [h1, smul_smul]

/-! ## Local stochastic Pauli strings -/

def LSS {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → V → Pauli) (q : ℝ) : Prop :=
  Measurable X ∧ ∀ S : Finset V, μ {ω | ∀ v ∈ S, X ω v ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ S.card)

theorem lss_of_fault {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ} (F : Ω → Fault D V)
    (p : ℝ) (hF : IsLocalStochastic μ F p) (t : Fin D) : LSS μ (fun ω => F ω t) p := by
  refine ⟨(measurable_of_countable (fun G : Fault D V => G t)).comp hF.1, fun S => ?_⟩
  have h := hF.2 (S.image (fun v => (t, v)))
  rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)] at h
  refine le_trans (measure_mono ?_) h
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  intro w hw
  rw [Finset.mem_image] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hω v hv

theorem lss_to_string {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → V → Pauli) (q : ℝ)
    (h : LSS μ X q) : IsLocalStochasticString μ X q := by
  refine ⟨(measurable_of_countable (fun (P : V → Pauli) (_ : Fin 1) => P)).comp h.1, fun W => ?_⟩
  have hinj : Set.InjOn Prod.snd (W : Set (Fin 1 × V)) := by
    intro a _ b _ hab
    exact Prod.ext (Subsingleton.elim _ _) hab
  have h2 := h.2 (W.image Prod.snd)
  rw [Finset.card_image_of_injOn hinj] at h2
  refine le_trans (measure_mono ?_) h2
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  intro v hv
  rw [Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have := hω hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

theorem supp_card_le (g : Gate V) (hg : WFg g) : g.support.card ≤ 2 := by
  obtain ⟨hc, _⟩ := hg
  cases g with
  | idle q => simp [Gate.support]
  | u1 q U => simp [Gate.support]
  | u2 q₁ q₂ U => exact Finset.card_le_two
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])

theorem lss_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (hg : ∀ g ∈ L, WFg g)
    (X : Ω → V → Pauli) (q : ℝ) (hq : 0 ≤ q) (h : LSS μ X q) :
    LSS μ (fun ω => conjPauli (layerKraus L z0 y0) (X ω)) (Real.sqrt (2 * q)) := by
  refine ⟨(measurable_of_countable (conjPauli (layerKraus L z0 y0))).comp h.1, fun S => ?_⟩
  have lc : ∀ ω v, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I →
      ∃ g ∈ L, v ∈ g.support ∧ ∃ u ∈ g.support, X ω u ≠ Pauli.I := by
    intro ω v hv
    obtain ⟨c, hc, Q, h1, h2⟩ := conj_layer L hL hg (X ω)
    rw [conjPauli_eq hc h1] at hv
    exact h2 v hv
  by_cases hq2 : 1 < 2 * q
  · calc μ _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * q) ^ S.card) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply one_le_pow₀
          rw [Real.one_le_sqrt]; exact hq2.le
  push Not at hq2
  have hdj : ∀ i j : Fin L.length, i ≠ j → Disjoint (L.get i).support (L.get j).support := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_iff_get.mp hL.1 i j hlt
    · exact (List.pairwise_iff_get.mp hL.1 j i hlt).symm
  set GS : Finset (Fin L.length) :=
    Finset.univ.filter (fun i => ∃ v ∈ S, v ∈ (L.get i).support) with hGS
  set Cs := GS.pi (fun i => (L.get i).support) with hCs
  let T : ((i : Fin L.length) → i ∈ GS → V) → Finset V := fun c =>
    GS.attach.image (fun ii => c ii.1 ii.2)
  have hTcard : ∀ c ∈ Cs, GS.card ≤ (T c).card := by
    intro c hc
    rw [← Finset.card_attach (s := GS)]
    apply le_of_eq
    symm
    apply Finset.card_image_of_injective
    intro ii jj hij
    by_contra hne
    have hne' : ii.1 ≠ jj.1 := fun h => hne (Subtype.ext h)
    have h1 := Finset.mem_pi.mp hc ii.1 ii.2
    have h2 := Finset.mem_pi.mp hc jj.1 jj.2
    simp only at hij
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdj _ _ hne') h1 h2
  have hEsub : {ω | ∀ v ∈ S, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I} ⊆
      ⋃ c ∈ Cs, {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} := by
    intro ω hω
    have hch : ∀ i (hi : i ∈ GS), ∃ u ∈ (L.get i).support, X ω u ≠ Pauli.I := by
      intro i hi
      simp only [hGS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨v, hvS, hvi⟩ := hi
      obtain ⟨g, hgL, hvg, u, hug, hu⟩ := lc ω v (hω v hvS)
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hgL
      have hij : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdj _ _ hne) hvg hvi
      subst hij
      exact ⟨u, hug, hu⟩
    choose c hc1 hc2 using hch
    rw [Set.mem_iUnion₂]
    refine ⟨c, Finset.mem_pi.mpr hc1, ?_⟩
    intro u hu
    simp only [T, Finset.mem_image, Finset.mem_attach, true_and] at hu
    obtain ⟨ii, rfl⟩ := hu
    exact hc2 ii.1 ii.2
  have hterm : ∀ c ∈ Cs, μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ GS.card) := by
    intro c hc
    calc μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ (T c).card) := h.2 (T c)
      _ ≤ ENNReal.ofReal (q ^ GS.card) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq (by linarith) (hTcard c hc))
  have hCscard : (Cs.card : ℝ) ≤ (2 : ℝ) ^ GS.card := by
    rw [hCs, Finset.card_pi]
    push_cast
    calc (∏ i ∈ GS, (((L.get i).support.card : ℕ) : ℝ)) ≤ ∏ _i ∈ GS, (2 : ℝ) :=
          Finset.prod_le_prod (fun i _ => by positivity)
            (fun i _ => by exact_mod_cast supp_card_le _ (hg _ (List.get_mem _ _)))
      _ = (2 : ℝ) ^ GS.card := by rw [Finset.prod_const]
  have hScard : S.card ≤ 2 * GS.card := by
    have hsub : S ⊆ GS.biUnion (fun i => (L.get i).support) := by
      intro v hv
      obtain ⟨g, hgL, hvg⟩ := hL.2 v
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hgL
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, hvg⟩
      simp only [hGS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hv, hvg⟩
    calc S.card ≤ (GS.biUnion (fun i => (L.get i).support)).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ GS, (L.get i).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ GS, 2 := Finset.sum_le_sum fun i _ => supp_card_le _ (hg _ (List.get_mem _ _))
      _ = 2 * GS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsq : 0 ≤ Real.sqrt (2 * q) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (2 * q) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hq2
  calc μ {ω | ∀ v ∈ S, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I}
      ≤ μ (⋃ c ∈ Cs, {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I}) := measure_mono hEsub
    _ ≤ ∑ c ∈ Cs, μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} := measure_biUnion_finset_le Cs _
    _ ≤ ∑ _c ∈ Cs, ENNReal.ofReal (q ^ GS.card) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Cs.card : ℝ) * q ^ GS.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * q) ^ GS.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hCscard (by positivity)
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * q) ^ S.card) := by
        apply ENNReal.ofReal_le_ofReal
        calc (2 * q) ^ GS.card = Real.sqrt (2 * q) ^ (2 * GS.card) := by
              rw [pow_mul, Real.sq_sqrt (by linarith)]
          _ ≤ Real.sqrt (2 * q) ^ S.card := pow_le_pow_of_le_one hsq hsq1 hScard

theorem iter_nonneg (p : ℝ) (hp : 0 ≤ p) (j : ℕ) : 0 ≤ (fun x : ℝ => Real.sqrt (2 * x))^[j] p := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact Real.sqrt_nonneg _

theorem claim513 {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsUnitaryClifford) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) (k : ℕ) (hk : k < C.depth) :
    IsLocalStochasticString μ
      (fun ω => conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩))
      ((fun x : ℝ => Real.sqrt (2 * x))^[k] p) := by
  have hs : C.depth - 1 - k + 1 + k = C.depth := by omega
  have hlay : ∀ i < k, Circuit.IsPartitionLayer (C.layerAt (C.depth - 1 - k + 1 + i)) ∧
      ∀ g ∈ C.layerAt (C.depth - 1 - k + 1 + i), WFg g := by
    intro i hi
    have ht : C.depth - 1 - k + 1 + i < C.depth := by omega
    obtain ⟨hwf, hcl⟩ := hC
    obtain ⟨h1, h2⟩ := hwf.1 _ ht
    refine ⟨h1, fun g hg => ⟨hcl _ g hg, ?_⟩⟩
    intro q₁ q₂ U hgU
    have := h2 g hg
    subst hgU
    exact this.1
  have key : ∀ ω, conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩) =
      iterConj C (C.depth - 1 - k) k (F ω ⟨C.depth - 1 - k, by omega⟩) := by
    intro ω
    rw [unitaryAfter_eq C _ k hs]
    obtain ⟨c, hc, h⟩ := iterConj_spec C (C.depth - 1 - k) (F ω ⟨C.depth - 1 - k, by omega⟩) k hlay
    exact conjPauli_eq hc h
  have hind : ∀ j ≤ k, LSS μ (fun ω => iterConj C (C.depth - 1 - k) j (F ω ⟨C.depth - 1 - k, by omega⟩))
      ((fun x : ℝ => Real.sqrt (2 * x))^[j] p) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact lss_of_fault μ F p hF ⟨C.depth - 1 - k, by omega⟩
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨hL, hg⟩ := hlay j (by omega)
      exact lss_step μ _ hL hg _ _ (iter_nonneg p hp0 j) h1
  have hfun : (fun ω => conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩)) =
      (fun ω => iterConj C (C.depth - 1 - k) k (F ω ⟨C.depth - 1 - k, by omega⟩)) := funext key
  rw [hfun]
  exact lss_to_string μ _ _ (hind k le_rfl)

end CP

namespace L512

open Matrix CP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Unitarity -/

theorem tensorOp_one : tensorOp (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext v; exact hh v (Finset.mem_univ v)

theorem pmat_unitary (P : Pauli) : P.mat * (P.mat)ᴴ = 1 := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])

theorem pmat_unitary' (P : Pauli) : (P.mat)ᴴ * P.mat = 1 := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])

theorem pauliOp_unitary (P : V → Pauli) : pauliOp P * (pauliOp P)ᴴ = 1 := by
  unfold pauliOp
  rw [conjTranspose_tensorOp, tensorOp_mul]
  simp only [pmat_unitary]
  exact tensorOp_one

theorem pauliOp_mem (P : V → Pauli) : pauliOp P ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact pauliOp_unitary P

theorem onQubit_mem (q : V) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    onQubit q U ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU' : U * Uᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU; exact hU
  unfold onQubit
  rw [conjTranspose_tensorOp, tensorOp_mul]
  have : (fun v => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v *
      (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v)ᴴ) = fun _ => 1 := by
    funext v
    by_cases hv : v = q
    · subst hv; simp [hU']
    · simp [Function.update_of_ne hv]
  rw [this, tensorOp_one]

theorem TS_one {q₁ q₂ : V} (hq : q₁ ≠ q₂) : TS q₁ q₂ 1 (fun _ => 1) = 1 := by
  rw [← onPair_eq_TS]
  ext i j
  simp only [onPair, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    have : ∃ v, i v ≠ j v := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨v, hv⟩ := this
    by_cases h1 : v = q₁
    · subst h1
      rw [if_neg (by intro hh; exact hv (congrArg Prod.fst hh)), zero_mul]
    · by_cases h2 : v = q₂
      · subst h2
        rw [if_neg (by intro hh; exact hv (congrArg Prod.snd hh)), zero_mul]
      · apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        simp [h1, h2, hv]

theorem onPair_mem {q₁ q₂ : V} (hq : q₁ ≠ q₂) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    onPair q₁ q₂ U ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU' : U * Uᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU; exact hU
  rw [onPair_eq_TS, TS_conjTranspose, TS_mul hq, hU']
  simp only [Matrix.conjTranspose_one, Matrix.mul_one]
  exact TS_one hq

theorem gate_mem (g : Gate V) (hg : WFg g) :
    Gate.kraus z0 y0 g ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  obtain ⟨hc, hw⟩ := hg
  cases g with
  | idle q => exact Submonoid.one_mem _
  | u1 q U => exact onQubit_mem q U hc.1
  | u2 q₁ q₂ U => exact onPair_mem (hw q₁ q₂ U rfl) U hc.1
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])

theorem layer_mem (L : List (Gate V)) (hg : ∀ g ∈ L, WFg g) :
    layerKraus L z0 y0 ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  unfold layerKraus
  apply Submonoid.list_prod_mem
  intro M hM
  rw [List.mem_map] at hM
  obtain ⟨g, hgL, rfl⟩ := hM
  exact gate_mem g (hg g hgL)

theorem kraus_indep (g : Gate V) (hg : WFg g) (x : Record) (y : V → Fin 2) :
    Gate.kraus x y g = Gate.kraus z0 y0 g := by
  obtain ⟨hc, hw⟩ := hg
  cases g with
  | idle q => rfl
  | u1 q U => rfl
  | u2 q₁ q₂ U => rfl
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])

theorem layer_indep (L : List (Gate V)) (hg : ∀ g ∈ L, WFg g) (x : Record) (y : V → Fin 2) :
    layerKraus L x y = layerKraus L z0 y0 := by
  unfold layerKraus
  congr 1
  apply List.map_congr_left
  intro g hgL
  exact kraus_indep g (hg g hgL) x y

def psign (P Q : Pauli) : ℂ := if P.2 = 1 ∧ Q.1 = 1 then -1 else 1

theorem pmat_mul (P Q : Pauli) : P.mat * Q.mat = psign P Q • (P + Q).mat := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, psign, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two])

theorem pauliOp_mul (P Q : V → Pauli) :
    pauliOp P * pauliOp Q = (∏ v, psign (P v) (Q v)) • pauliOp (P + Q) := by
  unfold pauliOp
  rw [tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext v
  rw [pmat_mul]; rfl

theorem pauliOp_zero : pauliOp (0 : V → Pauli) = 1 := by
  have : (fun v => ((0 : V → Pauli) v).mat) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext v; exact pmat_I
  unfold pauliOp; rw [this, tensorOp_one]

/-- unit-modulus constants -/
def UM (c : ℂ) : Prop := star c * c = 1

theorem UM.mul {a b : ℂ} (ha : UM a) (hb : UM b) : UM (a * b) := by
  unfold UM at *
  rw [star_mul', show star a * star b * (a * b) = (star a * a) * (star b * b) by ring, ha, hb,
    mul_one]

theorem UM_one : UM 1 := by simp [UM]

theorem UM_ne_zero {c : ℂ} (h : UM c) : c ≠ 0 := by
  rintro rfl; simp [UM] at h

theorem UM_of_conj {K : Op V} (hK : K ∈ Matrix.unitaryGroup (V → Fin 2) ℂ) {P Q : V → Pauli} {c : ℂ}
    (h : K * pauliOp P * Kᴴ = c • pauliOp Q) : UM c := by
  have hK' : Kᴴ * K = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
  have hK'' : K * Kᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hK; exact hK
  have e1 : (K * pauliOp P * Kᴴ) * (K * pauliOp P * Kᴴ)ᴴ = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc K * pauliOp P * Kᴴ * (K * ((pauliOp P)ᴴ * Kᴴ))
        = K * pauliOp P * (Kᴴ * K) * (pauliOp P)ᴴ * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hK', Matrix.mul_one, Matrix.mul_assoc K, pauliOp_unitary, Matrix.mul_one, hK'']
  rw [h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauliOp_unitary] at e1
  have := congrArg (fun M => M (fun _ => 0) (fun _ => 0)) e1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
  unfold UM
  rw [mul_comm]; exact this

theorem psign_UM (P Q : V → Pauli) : UM (∏ v, psign (P v) (Q v)) := by
  have : ∀ v, UM (psign (P v) (Q v)) := by
    intro v; unfold UM psign; split_ifs <;> simp
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp [UM_one]
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (this a).mul ih

theorem conj_UM {c : ℂ} (hc : UM c) (K ρ : Op V) : conj (c • K) ρ = conj K ρ := by
  unfold conj
  unfold UM at hc
  have hc' : c * star c = 1 := by rw [mul_comm]; exact hc
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, hc',
    one_smul]

def Good (L : List (Gate V)) : Prop := Circuit.IsPartitionLayer L ∧ ∀ g ∈ L, WFg g

theorem conjPauli_add (L : List (Gate V)) (hL : Good L) (P Q : V → Pauli) :
    conjPauli (layerKraus L z0 y0) (P + Q) =
      conjPauli (layerKraus L z0 y0) P + conjPauli (layerKraus L z0 y0) Q := by
  set K := layerKraus L z0 y0
  obtain ⟨cP, hcP, P', hP, _⟩ := conj_layer L hL.1 hL.2 P
  obtain ⟨cQ, hcQ, Q', hQ, _⟩ := conj_layer L hL.1 hL.2 Q
  rw [conjPauli_eq hcP hP, conjPauli_eq hcQ hQ]
  have hK : K ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layer_mem L hL.2
  have hK' : Kᴴ * K = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
  set sg := ∏ v, psign (P v) (Q v)
  have hsg : sg ≠ 0 := UM_ne_zero (psign_UM P Q)
  have e1 : pauliOp (P + Q) = sg⁻¹ • (pauliOp P * pauliOp Q) := by
    rw [pauliOp_mul, smul_smul, inv_mul_cancel₀ hsg, one_smul]
  have e2 : K * pauliOp (P + Q) * Kᴴ =
      (sg⁻¹ * cP * cQ * ∏ v, psign (P' v) (Q' v)) • pauliOp (P' + Q') := by
    rw [e1]
    calc K * (sg⁻¹ • (pauliOp P * pauliOp Q)) * Kᴴ
        = sg⁻¹ • ((K * pauliOp P * Kᴴ) * (K * pauliOp Q * Kᴴ)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          calc K * (pauliOp P * pauliOp Q) * Kᴴ
              = K * pauliOp P * (Kᴴ * K) * pauliOp Q * Kᴴ := by
                rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (K * pauliOp P * Kᴴ) * (K * pauliOp Q * Kᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hP, hQ, Matrix.smul_mul, Matrix.mul_smul, pauliOp_mul]
          simp only [smul_smul]
          congr 1; ring
  have hne : sg⁻¹ * cP * cQ * ∏ v, psign (P' v) (Q' v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hsg) hcP) hcQ)
      (UM_ne_zero (psign_UM P' Q'))
  exact conjPauli_eq hne e2

theorem conjPauli_zero (L : List (Gate V)) (hL : Good L) :
    conjPauli (layerKraus L z0 y0) 0 = 0 := by
  have hK : layerKraus L z0 y0 ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layer_mem L hL.2
  have hK'' : layerKraus L z0 y0 * (layerKraus L z0 y0)ᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hK; exact hK
  apply conjPauli_eq one_ne_zero
  rw [pauliOp_zero, Matrix.mul_one, hK'', one_smul]

theorem conjPauli_sum (L : List (Gate V)) (hL : Good L) {ι : Type*} (S : Finset ι)
    (f : ι → V → Pauli) :
    conjPauli (layerKraus L z0 y0) (∑ i ∈ S, f i) = ∑ i ∈ S, conjPauli (layerKraus L z0 y0) (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [conjPauli_zero L hL]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, conjPauli_add L hL, ih]

theorem iterConj_zero_fun (C : Circuit V) (s j : ℕ)
    (hgood : ∀ i < j, Good (C.layerAt (s + 1 + i))) : iterConj C s j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterConj]
    rw [ih (fun i hi => hgood i (by omega))]
    exact conjPauli_zero _ (hgood j (by omega))

/-! ## The noisy Kraus operator of a unitary circuit -/

noncomputable def Kn (C : Circuit V) (f : ℕ → V → Pauli) (n : ℕ) : Op V :=
  ((List.range n).map fun t => pauliOp (f t) * layerKraus (C.layerAt t) z0 y0).reverse.prod

noncomputable def Wn (C : Circuit V) (n : ℕ) : Op V :=
  ((List.range n).map fun t => layerKraus (C.layerAt t) z0 y0).reverse.prod

noncomputable def An (C : Circuit V) (f : ℕ → V → Pauli) (n : ℕ) : V → Pauli :=
  ∑ s ∈ Finset.range n, iterConj C s (n - 1 - s) (f s)

theorem kraus_prefix (C : Circuit V) (hgood : ∀ t < C.depth, Good (C.layerAt t))
    (f : ℕ → V → Pauli) (n : ℕ) (hn : n ≤ C.depth) :
    ∃ c, UM c ∧ Kn C f n = c • (pauliOp (An C f n) * Wn C n) := by
  induction n with
  | zero => exact ⟨1, UM_one, by simp [Kn, Wn, An, pauliOp_zero]⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih (by omega)
    have hL := hgood n (by omega)
    set Ln := layerKraus (C.layerAt n) z0 y0
    have hK : Ln ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layer_mem _ hL.2
    have hK' : Lnᴴ * Ln = 1 := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
    obtain ⟨c', hc', B, hB, _⟩ := conj_layer _ hL.1 hL.2 (An C f n)
    have hBc : conjPauli Ln (An C f n) = B := conjPauli_eq hc' hB
    have hUM' : UM c' := UM_of_conj hK hB
    have hA : An C f (n + 1) = f n + B := by
      rw [← hBc]
      unfold An
      rw [conjPauli_sum _ hL, Finset.sum_range_succ, add_comm]
      congr 1
      · simp [iterConj]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        have e : n + 1 - 1 - s = (n - 1 - s) + 1 := by omega
        rw [e]
        simp only [iterConj]
        have e2 : s + 1 + (n - 1 - s) = n := by omega
        rw [e2]
    have hKn : Kn C f (n + 1) = (pauliOp (f n) * Ln) * Kn C f n := by
      simp [Kn, List.range_succ, List.map_append, List.reverse_append, Ln]
    have hWn : Wn C (n + 1) = Ln * Wn C n := by
      simp [Wn, List.range_succ, List.map_append, List.reverse_append, Ln]
    refine ⟨c * c' * ∏ v, psign (f n v) (B v), (hc.mul hUM').mul (psign_UM _ _), ?_⟩
    rw [hKn, h, hA, hWn]
    calc pauliOp (f n) * Ln * (c • (pauliOp (An C f n) * Wn C n))
        = c • (pauliOp (f n) * (Ln * pauliOp (An C f n) * Lnᴴ) * (Ln * Wn C n)) := by
          rw [Matrix.mul_smul]
          congr 1
          calc pauliOp (f n) * Ln * (pauliOp (An C f n) * Wn C n)
              = pauliOp (f n) * Ln * pauliOp (An C f n) * (Lnᴴ * Ln) * Wn C n := by
                rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = (c * c' * ∏ v, psign (f n v) (B v)) • (pauliOp (f n + B) * (Ln * Wn C n)) := by
          rw [hB, Matrix.mul_smul, Matrix.smul_mul, pauliOp_mul, Matrix.smul_mul, smul_smul,
            smul_smul]

def extF {D : ℕ} (F : Fault D V) : ℕ → V → Pauli :=
  fun s => if h : s < D then F ⟨s, h⟩ else fun _ => Pauli.I

theorem noisyKraus_eq (C : Circuit V) (hgood : ∀ t < C.depth, Good (C.layerAt t))
    (F : Fault C.depth V) (x : Record) (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F x y = Kn C (extF F) C.depth := by
  unfold Circuit.noisyKraus Kn
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hi : i < C.depth := by simpa using h1
    simp only [extF, dif_pos hi]
    congr 1
    exact layer_indep _ (hgood i hi).2 x (y ⟨i, hi⟩)

theorem ls_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ} (F : Ω → Fault D V)
    {q q' : ℝ} (hF : IsLocalStochastic μ F q) (hq : 0 ≤ q) (hqq : q ≤ q') :
    IsLocalStochastic μ F q' :=
  ⟨hF.1, fun W => (hF.2 W).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq hqq _))⟩

theorem string_to_last {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ}
    (X : Ω → V → Pauli) (q : ℝ) (hX : IsLocalStochasticString μ X q) :
    IsLocalStochastic μ (fun ω (t : Fin D) v => if t.val + 1 = D then X ω v else Pauli.I) q := by
  have hmX : Measurable X :=
    (measurable_of_countable (fun f : Fin 1 → V → Pauli => f 0)).comp hX.1
  refine ⟨(measurable_of_countable (fun (P : V → Pauli) (t : Fin D) v =>
    if t.val + 1 = D then P v else Pauli.I)).comp hmX, fun W => ?_⟩
  by_cases hall : ∀ w ∈ W, w.1.val + 1 = D
  · have hinj : Set.InjOn (fun w : Fin D × V => ((0 : Fin 1), w.2)) (W : Set (Fin D × V)) := by
      intro a ha b hb hab
      simp only [Prod.mk.injEq, true_and] at hab
      have h1 := hall a ha
      have h2 := hall b hb
      exact Prod.ext (Fin.ext (by omega)) hab
    have h := hX.2 (W.image fun w => ((0 : Fin 1), w.2))
    rw [Finset.card_image_of_injOn hinj] at h
    refine le_trans (measure_mono ?_) h
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    have := hω hw
    simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and, if_pos (hall w hw)] at this ⊢
    exact this
  · push Not at hall
    obtain ⟨w, hw, hwl⟩ := hall
    have : {ω | W ⊆ Fault.supp (fun (t : Fin D) (v : V) => if t.val + 1 = D then X ω v else Pauli.I)} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      have := hsub hw
      simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and, if_neg hwl] at this
      exact this rfl
    show μ {ω | W ⊆ Fault.supp (fun (t : Fin D) (v : V) => if t.val + 1 = D then X ω v else Pauli.I)} ≤ _
    rw [this, measure_empty]; exact bot_le

theorem iter_bound (p : ℝ) (hp0 : 0 ≤ p) (i : ℕ) :
    (fun x : ℝ => Real.sqrt (2 * x))^[i] p ≤ 2 * p ^ ((2 : ℝ) ^ (-(i : ℝ))) := by
  induction i with
  | zero => simp; linarith
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    calc Real.sqrt (2 * (fun x : ℝ => Real.sqrt (2 * x))^[i] p)
        ≤ Real.sqrt (2 * (2 * p ^ ((2 : ℝ) ^ (-(i : ℝ))))) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * p ^ ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ))) := by
          rw [← mul_assoc, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp0]
          congr 1
          push_cast
          rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg_one]
          ring

end L512


namespace InflK

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Noisy Kraus products over lists of layers -/

noncomputable def KR (Ls : List (List (Gate V))) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2)
    (x : Record) : Op V :=
  ((List.range Ls.length).map fun s => pauliOp (f s) * layerKraus (Ls.getD s []) x (y s)).reverse.prod

theorem KR_nil (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2) (x : Record) :
    KR ([] : List (List (Gate V))) f y x = 1 := by
  simp [KR]

theorem KR_cons (L : List (Gate V)) (Ls : List (List (Gate V))) (f : ℕ → V → Pauli)
    (y : ℕ → V → Fin 2) (x : Record) :
    KR (L :: Ls) f y x = KR Ls (fun s => f (s + 1)) (fun s => y (s + 1)) x *
      (pauliOp (f 0) * layerKraus L x (y 0)) := by
  simp only [KR, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem KR_append (A B : List (List (Gate V))) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2)
    (x : Record) :
    KR (A ++ B) f y x =
      KR B (fun s => f (s + A.length)) (fun s => y (s + A.length)) x * KR A f y x := by
  induction A generalizing f y with
  | nil => simp [KR_nil]
  | cons L A ih =>
    rw [List.cons_append, KR_cons, ih, KR_cons, mul_assoc]
    simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem layerKraus_idle (x : Record) (y : V → Fin 2) : layerKraus (idleLayer V) x y = 1 := by
  unfold layerKraus idleLayer
  rw [List.map_map]
  have : (Gate.kraus x y ∘ Gate.idle : V → Op V) = fun _ => 1 := by
    funext q; rfl
  rw [this]
  simp

theorem KR_idle (g : ℕ) (f : ℕ → V → Pauli) (y : ℕ → V → Fin 2) (x : Record) :
    KR (List.replicate g (idleLayer V)) f y x =
      ((List.range g).map fun s => pauliOp (f s)).reverse.prod := by
  unfold KR
  rw [List.length_replicate]
  congr 2
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_replicate, layerKraus_idle,
    mul_one]


def extF {D : ℕ} (F : Fault D V) : ℕ → V → Pauli :=
  fun s => if h : s < D then F ⟨s, h⟩ else fun _ => Pauli.I

def extY {D : ℕ} (y : Fin D → V → Fin 2) : ℕ → V → Fin 2 :=
  fun s => if h : s < D then y ⟨s, h⟩ else fun _ => 0

theorem KR_congr (Ls : List (List (Gate V))) (f f₂ : ℕ → V → Pauli) (y y₂ : ℕ → V → Fin 2)
    (x : Record) (hf : ∀ s < Ls.length, f s = f₂ s) (hy : ∀ s < Ls.length, y s = y₂ s) :
    KR Ls f y x = KR Ls f₂ y₂ x := by
  unfold KR
  congr 2
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [hf s hs, hy s hs]

theorem noisyKraus_eq (C : Circuit V) (F : Fault C.depth V) (x : Record) (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F x y = KR C.layers (extF F) (extY y) x := by
  unfold Circuit.noisyKraus KR
  congr 2
  apply List.ext_getElem
  · simp [Circuit.depth]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hi : i < C.depth := by simpa using h1
    simp only [extF, extY, dif_pos hi, Circuit.layerAt]
    rfl


theorem restrict_refl (Φ : Op V → Op V) (ρ : Op V) :
    restrictChannel (Function.Embedding.refl V) Φ ρ = Φ ρ := by
  unfold restrictChannel
  have h1 : embedState (Function.Embedding.refl V) ρ = ρ := by
    ext i j
    unfold embedState
    rw [Matrix.of_apply, if_pos]
    · rfl
    · intro v hv
      exact absurd rfl (hv v)
  rw [h1]
  ext a b
  unfold ptraceTo
  rw [Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [if_pos]
      refine ⟨rfl, rfl, fun v hv => absurd rfl (hv v)⟩
    · intro j _ hj
      rw [if_neg]
      intro h; exact hj h.2.1
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h; exact hi h.1
  · intro h; exact absurd (Finset.mem_univ a) h


end InflK

namespace Alt

open Matrix CP L512 InflK

variable {V : Type*} [Fintype V] [DecidableEq V]

def isPMI : Gate V → Bool
  | .idle _ => true
  | .prep _ => true
  | .meas _ _ => true
  | _ => false

noncomputable def idles (g : Gate V) : List (Gate V) := g.support.toList.map Gate.idle

noncomputable def splitA (L : List (Gate V)) : List (Gate V) :=
  L.flatMap fun g => if isPMI g then [g] else idles g

noncomputable def splitB (L : List (Gate V)) : List (Gate V) :=
  L.flatMap fun g => if isPMI g then idles g else [g]

noncomputable def altList (Ls : List (List (Gate V))) : List (List (Gate V)) :=
  Ls.flatMap fun L => [splitA L, splitB L]

noncomputable def alt (C : Circuit V) : Circuit V := ⟨altList C.layers⟩

theorem altList_cons (L : List (Gate V)) (Ls : List (List (Gate V))) :
    altList (L :: Ls) = splitA L :: splitB L :: altList Ls := by
  simp [altList]

theorem altList_length (Ls : List (List (Gate V))) : (altList Ls).length = 2 * Ls.length := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => rw [altList_cons]; simp [ih]; ring

theorem alt_depth (C : Circuit V) : (alt C).depth = 2 * C.depth := by
  simp [alt, Circuit.depth, altList_length]

theorem altList_even (Ls : List (List (Gate V))) (t : ℕ) :
    (altList Ls).getD (2 * t) [] = splitA (Ls.getD t []) := by
  induction Ls generalizing t with
  | nil => simp [altList, splitA]
  | cons L Ls ih =>
    rw [altList_cons]
    cases t with
    | zero => simp
    | succ t =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ, ih,
        List.getD_cons_succ]

theorem altList_odd (Ls : List (List (Gate V))) (t : ℕ) :
    (altList Ls).getD (2 * t + 1) [] = splitB (Ls.getD t []) := by
  induction Ls generalizing t with
  | nil => simp [altList, splitB]
  | cons L Ls ih =>
    rw [altList_cons]
    cases t with
    | zero => simp
    | succ t =>
      rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, List.getD_cons_succ,
        List.getD_cons_succ, ih, List.getD_cons_succ]

theorem alt_even (C : Circuit V) (t : ℕ) : (alt C).layerAt (2 * t) = splitA (C.layerAt t) :=
  altList_even C.layers t

theorem alt_odd (C : Circuit V) (t : ℕ) : (alt C).layerAt (2 * t + 1) = splitB (C.layerAt t) :=
  altList_odd C.layers t

theorem mem_idles {g h : Gate V} : h ∈ idles g ↔ ∃ v ∈ g.support, h = Gate.idle v := by
  simp [idles, eq_comm]

theorem mem_splitA {L : List (Gate V)} {h : Gate V} :
    h ∈ splitA L ↔ ∃ g ∈ L, (isPMI g = true ∧ h = g) ∨ (isPMI g = false ∧ h ∈ idles g) := by
  simp only [splitA, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hh⟩
    refine ⟨g, hg, ?_⟩
    by_cases hp : isPMI g = true
    · rw [if_pos hp, List.mem_singleton] at hh; exact Or.inl ⟨hp, hh⟩
    · rw [if_neg hp] at hh; exact Or.inr ⟨by simpa using hp, hh⟩
  · rintro ⟨g, hg, h1 | h2⟩
    · refine ⟨g, hg, ?_⟩; rw [if_pos h1.1, List.mem_singleton]; exact h1.2
    · refine ⟨g, hg, ?_⟩; rw [if_neg (by simp [h2.1])]; exact h2.2

theorem mem_splitB {L : List (Gate V)} {h : Gate V} :
    h ∈ splitB L ↔ ∃ g ∈ L, (isPMI g = false ∧ h = g) ∨ (isPMI g = true ∧ h ∈ idles g) := by
  simp only [splitB, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hh⟩
    refine ⟨g, hg, ?_⟩
    by_cases hp : isPMI g = true
    · rw [if_pos hp] at hh; exact Or.inr ⟨hp, hh⟩
    · rw [if_neg hp, List.mem_singleton] at hh; exact Or.inl ⟨by simpa using hp, hh⟩
  · rintro ⟨g, hg, h1 | h2⟩
    · refine ⟨g, hg, ?_⟩; rw [if_neg (by simp [h1.1]), List.mem_singleton]; exact h1.2
    · refine ⟨g, hg, ?_⟩; rw [if_pos h2.1]; exact h2.2

/-! ## Kraus operators of the split layers -/

theorem prod_flatMap' {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

theorem kraus_idles (g : Gate V) (x : Record) (y : V → Fin 2) :
    ((idles g).map (Gate.kraus x y)).prod = 1 := by
  unfold idles
  rw [List.map_map]
  have : (Gate.kraus x y ∘ Gate.idle : V → Op V) = fun _ => 1 := by funext q; rfl
  rw [this]
  simp

theorem layerKraus_splitA (L : List (Gate V)) (x : Record) (y : V → Fin 2) :
    layerKraus (splitA L) x y = (L.map fun g => if isPMI g then Gate.kraus x y g else 1).prod := by
  unfold layerKraus splitA
  rw [List.map_flatMap, prod_flatMap']
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · simp
  · exact kraus_idles g x y

theorem layerKraus_splitB (L : List (Gate V)) (x : Record) (y : V → Fin 2) :
    layerKraus (splitB L) x y = (L.map fun g => if isPMI g then 1 else Gate.kraus x y g).prod := by
  unfold layerKraus splitB
  rw [List.map_flatMap, prod_flatMap']
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact kraus_idles g x y
  · simp

/-! ## Commutation of operators on disjoint qubits -/

theorem tensorOp_eq_TS {q₁ q₂ : V} (hq : q₁ ≠ q₂) (G : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp G = TS q₁ q₂ (Matrix.kroneckerMap (· * ·) (G q₁) (G q₂)) G := by
  ext i j
  simp only [tensorOp, TS, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [prod_split hq]

theorem onQubit_comm {q q' : V} (hq : q ≠ q') (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q M * onQubit q' M' = onQubit q' M' * onQubit q M := by
  unfold onQubit
  rw [tensorOp_mul, tensorOp_mul]
  congr 1
  funext v
  by_cases h1 : v = q
  · subst h1; simp [Function.update_of_ne hq]
  · by_cases h2 : v = q'
    · subst h2; simp [Function.update_of_ne h1]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem onQubit_onPair_comm {q q₁ q₂ : V} (h1 : q ≠ q₁) (h2 : q ≠ q₂) (h12 : q₁ ≠ q₂)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    onQubit q M * onPair q₁ q₂ U = onPair q₁ q₂ U * onQubit q M := by
  unfold onQubit
  rw [tensorOp_eq_TS h12, onPair_eq_TS, TS_mul h12, TS_mul h12]
  rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  congr 1
  funext v
  simp

theorem onQubit_apply (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : V → Fin 2) :
    onQubit q M i j = M (i q) (j q) * (if ∀ v, v ≠ q → i v = j v then 1 else 0) := by
  unfold onQubit tensorOp
  rw [Matrix.of_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
    Function.update_self]
  congr 1
  have : ∀ v ∈ Finset.univ.erase q,
      Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q M v (i v) (j v) =
      if i v = j v then 1 else 0 := by
    intro v hv
    rw [Finset.mem_erase] at hv
    rw [Function.update_of_ne hv.1, Matrix.one_apply]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h v hv; exact h v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  · intro h v hv; exact h v (Finset.mem_erase.mp hv).1

theorem onQubit_supp_comm {q : V} {S : Finset V} {A : Op V} (hS : IsSupportedOn S A) (hq : q ∉ S)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : onQubit q M * A = A * onQubit q M := by
  obtain ⟨B, hB⟩ := hS
  ext i k
  simp only [Matrix.mul_apply, onQubit_apply]
  -- reduce both sums to a single term
  have hL : ∑ j, M (i q) (j q) * (if ∀ v, v ≠ q → i v = j v then 1 else 0) * A j k =
      M (i q) (k q) * A (Function.update i q (k q)) k := by
    rw [Finset.sum_eq_single (Function.update i q (k q))]
    · rw [if_pos (fun v hv => by rw [Function.update_of_ne hv]), Function.update_self, mul_one]
    · intro j _ hj
      by_cases hc : ∀ v, v ≠ q → i v = j v
      · rw [if_pos hc, mul_one]
        have hjq : j q ≠ k q := by
          intro hh; apply hj; funext v
          by_cases hv : v = q
          · subst hv; rw [Function.update_self, hh]
          · rw [Function.update_of_ne hv, hc v hv]
        rw [hB j k, if_neg (fun h => hjq (h q hq)), mul_zero]
      · rw [if_neg hc, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ j, A i j * (M (j q) (k q) * (if ∀ v, v ≠ q → j v = k v then 1 else 0)) =
      A i (Function.update k q (i q)) * M (i q) (k q) := by
    rw [Finset.sum_eq_single (Function.update k q (i q))]
    · rw [if_pos (fun v hv => by rw [Function.update_of_ne hv]), Function.update_self, mul_one]
    · intro j _ hj
      by_cases hc : ∀ v, v ≠ q → j v = k v
      · rw [if_pos hc, mul_one]
        have hjq : i q ≠ j q := by
          intro hh; apply hj; funext v
          by_cases hv : v = q
          · subst hv; rw [Function.update_self, hh]
          · rw [Function.update_of_ne hv, hc v hv]
        rw [hB i j, if_neg (fun h => hjq (h q hq)), zero_mul]
      · rw [if_neg hc, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, hB, hB]
  have e1 : (fun v : S => Function.update i q (k q) v.1) = fun v : S => i v.1 := by
    funext v; rw [Function.update_of_ne (fun h : v.1 = q => hq (h ▸ v.2))]
  have e2 : (fun v : S => Function.update k q (i q) v.1) = fun v : S => k v.1 := by
    funext v; rw [Function.update_of_ne (fun h : v.1 = q => hq (h ▸ v.2))]
  rw [e1, e2]
  have ec : (∀ v, v ∉ S → Function.update i q (k q) v = k v) ↔
      (∀ v, v ∉ S → i v = Function.update k q (i q) v) := by
    constructor
    · intro h v hv
      by_cases hvq : v = q
      · subst hvq; rw [Function.update_self]
      · rw [Function.update_of_ne hvq, ← h v hv, Function.update_of_ne hvq]
    · intro h v hv
      by_cases hvq : v = q
      · subst hvq; rw [Function.update_self]
      · rw [Function.update_of_ne hvq, h v hv, Function.update_of_ne hvq]
  by_cases hc : ∀ v, v ∉ S → Function.update i q (k q) v = k v
  · rw [if_pos hc, if_pos (ec.mp hc)]; ring
  · rw [if_neg hc, if_neg (fun h => hc (ec.mpr h))]; ring

/-! ## Layer conditions and the factorization `C_t = B_t A_t` -/

def GateOK : Gate V → Prop
  | .idle _ => True
  | .prep _ => True
  | .meas _ _ => True
  | .u1 _ U => IsClifford1 U
  | .u2 q₁ q₂ U => q₁ ≠ q₂ ∧ IsClifford2 U
  | .ctrl S U => ∀ x, U x ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧ IsSupportedOn S (U x) ∧
      ∃ P : V → Pauli, (∀ v, v ∉ S → P v = Pauli.I) ∧ ∃ c : ℂ, U x = c • pauliOp P

def LayerOK (L : List (Gate V)) : Prop :=
  L.Pairwise (fun g h => Disjoint g.support h.support) ∧ (∀ v, ∃ g ∈ L, v ∈ g.support) ∧
    ∀ g ∈ L, GateOK g

noncomputable def KA (x : Record) (y : V → Fin 2) (g : Gate V) : Op V :=
  if isPMI g then Gate.kraus x y g else 1

noncomputable def KB (x : Record) (y : V → Fin 2) (g : Gate V) : Op V :=
  if isPMI g then 1 else Gate.kraus x y g

theorem kraus_BA (x : Record) (y : V → Fin 2) (g : Gate V) :
    Gate.kraus x y g = KB x y g * KA x y g := by
  unfold KA KB; split_ifs <;> simp

theorem comm_AB (x : Record) (y : V → Fin 2) (g g' : Gate V)
    (hd : Disjoint g.support g'.support) (hg' : GateOK g') :
    Commute (KA x y g) (KB x y g') := by
  unfold KA KB
  by_cases h1 : isPMI g = true
  · by_cases h2 : isPMI g' = true
    · rw [if_pos h2]; exact Commute.one_right _
    · rw [if_pos h1, if_neg h2]
      cases g with
      | idle q => exact Commute.one_left _
      | u1 q U => simp [isPMI] at h1
      | u2 q₁ q₂ U => simp [isPMI] at h1
      | ctrl S U => simp [isPMI] at h1
      | prep q =>
        cases g' with
        | idle _ => simp [isPMI] at h2
        | prep _ => simp [isPMI] at h2
        | meas _ _ => simp [isPMI] at h2
        | u1 q' U =>
          have : q ≠ q' := by
            intro h; subst h; simp [Gate.support] at hd
          exact onQubit_comm this _ _
        | u2 q₁ q₂ U =>
          have hq1 : q ≠ q₁ := by intro h; subst h; simp [Gate.support] at hd
          have hq2 : q ≠ q₂ := by intro h; subst h; simp [Gate.support] at hd
          exact onQubit_onPair_comm hq1 hq2 hg'.1 _ _
        | ctrl S U =>
          have hq : q ∉ S := by
            intro h; simp [Gate.support] at hd; exact hd h
          exact onQubit_supp_comm (hg' x).2.1 hq _
      | meas q l =>
        cases g' with
        | idle _ => simp [isPMI] at h2
        | prep _ => simp [isPMI] at h2
        | meas _ _ => simp [isPMI] at h2
        | u1 q' U =>
          have : q ≠ q' := by
            intro h; subst h; simp [Gate.support] at hd
          exact onQubit_comm this _ _
        | u2 q₁ q₂ U =>
          have hq1 : q ≠ q₁ := by intro h; subst h; simp [Gate.support] at hd
          have hq2 : q ≠ q₂ := by intro h; subst h; simp [Gate.support] at hd
          exact onQubit_onPair_comm hq1 hq2 hg'.1 _ _
        | ctrl S U =>
          have hq : q ∉ S := by
            intro h; simp [Gate.support] at hd; exact hd h
          exact onQubit_supp_comm (hg' x).2.1 hq _
  · rw [if_neg h1]; exact Commute.one_left _

theorem layer_split (L : List (Gate V)) (hdisj : L.Pairwise (fun g h => Disjoint g.support h.support))
    (hok : ∀ g ∈ L, GateOK g) (x : Record) (y : V → Fin 2) :
    layerKraus L x y = layerKraus (splitB L) x y * layerKraus (splitA L) x y := by
  rw [layerKraus_splitA, layerKraus_splitB]
  induction L with
  | nil => simp [layerKraus]
  | cons g rest ih =>
    rw [List.pairwise_cons] at hdisj
    have ih' := ih hdisj.2 (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    unfold layerKraus at ih' ⊢
    rw [List.map_cons, List.prod_cons, ih', List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons]
    have hc : Commute (KA x y g) ((rest.map fun g => if isPMI g then 1 else Gate.kraus x y g).prod) := by
      apply Commute.list_prod_right
      intro b hb
      rw [List.mem_map] at hb
      obtain ⟨g', hg', rfl⟩ := hb
      have := comm_AB x y g g' (hdisj.1 g' hg') (hok g' (List.mem_cons_of_mem _ hg'))
      unfold KB at this
      exact this
    have eKB : KB x y g = if isPMI g then 1 else Gate.kraus x y g := rfl
    have eKA : KA x y g = if isPMI g then Gate.kraus x y g else 1 := rfl
    rw [← eKB, ← eKA, kraus_BA]
    calc KB x y g * KA x y g * ((rest.map fun g => if isPMI g then 1 else Gate.kraus x y g).prod *
          (rest.map fun g => if isPMI g then Gate.kraus x y g else 1).prod)
        = KB x y g * (KA x y g * (rest.map fun g => if isPMI g then 1 else Gate.kraus x y g).prod) *
          (rest.map fun g => if isPMI g then Gate.kraus x y g else 1).prod := by
          simp only [mul_assoc]
      _ = KB x y g * ((rest.map fun g => if isPMI g then 1 else Gate.kraus x y g).prod * KA x y g) *
          (rest.map fun g => if isPMI g then Gate.kraus x y g else 1).prod := by rw [hc.eq]
      _ = _ := by simp only [mul_assoc]

/-! ## Structure of the split layers -/

def BGate (g : Gate V) : Prop := isPMI g = false ∨ ∃ q, g = Gate.idle q

def AGate (g : Gate V) : Prop := isPMI g = true

theorem supp_sub_idles {g h : Gate V} (hh : h ∈ idles g) : h.support ⊆ g.support := by
  obtain ⟨v, hv, rfl⟩ := mem_idles.mp hh
  rw [show (Gate.idle v).support = {v} from rfl, Finset.singleton_subset_iff]
  exact hv

theorem idles_pairwise (g : Gate V) :
    (idles g).Pairwise (fun a b => Disjoint a.support b.support) := by
  unfold idles
  rw [List.pairwise_map]
  have hnd := Finset.nodup_toList g.support
  refine List.Pairwise.imp (fun {a b} hab => ?_) hnd
  show Disjoint ({a} : Finset V) {b}
  exact Finset.disjoint_singleton.mpr hab

theorem split_pairwise (L : List (Gate V)) (h : L.Pairwise (fun a b => Disjoint a.support b.support))
    (f : Gate V → List (Gate V))
    (hf : ∀ g, (f g).Pairwise (fun a b => Disjoint a.support b.support))
    (hsub : ∀ g, ∀ h ∈ f g, h.support ⊆ g.support) :
    (L.flatMap f).Pairwise (fun a b => Disjoint a.support b.support) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun g _ => hf g, ?_⟩
  refine List.Pairwise.imp (fun {a b} hab => ?_) h
  intro x hx y hy
  exact Finset.disjoint_of_subset_left (hsub a x hx) (Finset.disjoint_of_subset_right (hsub b y hy) hab)

theorem splitA_pairwise (L : List (Gate V)) (h : L.Pairwise (fun a b => Disjoint a.support b.support)) :
    (splitA L).Pairwise (fun a b => Disjoint a.support b.support) := by
  apply split_pairwise L h
  · intro g; split_ifs
    · exact List.pairwise_singleton _ _
    · exact idles_pairwise g
  · intro g h hh; split_ifs at hh
    · rw [List.mem_singleton] at hh; rw [hh]
    · exact supp_sub_idles hh

theorem splitB_pairwise (L : List (Gate V)) (h : L.Pairwise (fun a b => Disjoint a.support b.support)) :
    (splitB L).Pairwise (fun a b => Disjoint a.support b.support) := by
  apply split_pairwise L h
  · intro g; split_ifs
    · exact idles_pairwise g
    · exact List.pairwise_singleton _ _
  · intro g h hh; split_ifs at hh
    · exact supp_sub_idles hh
    · rw [List.mem_singleton] at hh; rw [hh]

theorem idle_mem_idles {g : Gate V} {v : V} (hv : v ∈ g.support) : Gate.idle v ∈ idles g :=
  mem_idles.mpr ⟨v, hv, rfl⟩

theorem splitA_cover (L : List (Gate V)) (h : ∀ v, ∃ g ∈ L, v ∈ g.support) (v : V) :
    ∃ g ∈ splitA L, v ∈ g.support := by
  obtain ⟨g, hg, hv⟩ := h v
  by_cases hp : isPMI g = true
  · exact ⟨g, mem_splitA.mpr ⟨g, hg, Or.inl ⟨hp, rfl⟩⟩, hv⟩
  · exact ⟨Gate.idle v, mem_splitA.mpr ⟨g, hg, Or.inr ⟨by simpa using hp, idle_mem_idles hv⟩⟩,
      by simp [Gate.support]⟩

theorem splitB_cover (L : List (Gate V)) (h : ∀ v, ∃ g ∈ L, v ∈ g.support) (v : V) :
    ∃ g ∈ splitB L, v ∈ g.support := by
  obtain ⟨g, hg, hv⟩ := h v
  by_cases hp : isPMI g = true
  · exact ⟨Gate.idle v, mem_splitB.mpr ⟨g, hg, Or.inr ⟨hp, idle_mem_idles hv⟩⟩,
      by simp [Gate.support]⟩
  · exact ⟨g, mem_splitB.mpr ⟨g, hg, Or.inl ⟨by simpa using hp, rfl⟩⟩, hv⟩

theorem splitB_gate (L : List (Gate V)) (hok : ∀ g ∈ L, GateOK g) (h : Gate V) (hh : h ∈ splitB L) :
    GateOK h ∧ BGate h := by
  obtain ⟨g, hg, h1 | h2⟩ := mem_splitB.mp hh
  · obtain ⟨hp, rfl⟩ := h1
    exact ⟨hok h hg, Or.inl hp⟩
  · obtain ⟨v, _, rfl⟩ := mem_idles.mp h2.2
    exact ⟨trivial, Or.inr ⟨v, rfl⟩⟩

theorem splitA_gate (L : List (Gate V)) (hok : ∀ g ∈ L, GateOK g) (h : Gate V) (hh : h ∈ splitA L) :
    GateOK h ∧ AGate h := by
  obtain ⟨g, hg, h1 | h2⟩ := mem_splitA.mp hh
  · obtain ⟨hp, rfl⟩ := h1
    exact ⟨hok h hg, hp⟩
  · obtain ⟨v, _, rfl⟩ := mem_idles.mp h2.2
    exact ⟨trivial, rfl⟩

theorem unique_mem {gs : List (Gate V)} (hd : gs.Pairwise (fun a b => Disjoint a.support b.support))
    {g g' : Gate V} (hg : g ∈ gs) (hg' : g' ∈ gs) {u : V} (hu : u ∈ g.support) (hu' : u ∈ g'.support) :
    g = g' := by
  induction gs with
  | nil => simp at hg
  | cons a rest ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.mp hg with rfl | hg2
    · rcases List.mem_cons.mp hg' with rfl | hg2'
      · rfl
      · exact absurd hu' (Finset.disjoint_left.mp (hd.1 g' hg2') hu)
    · rcases List.mem_cons.mp hg' with rfl | hg2'
      · exact absurd hu (Finset.disjoint_left.mp (hd.1 g hg2) hu')
      · exact ih hd.2 hg2 hg2'

/-! ## Conjugating Paulis through the unitary layers -/

def psgn (P : Pauli) : ℂ := if P.1 = 1 ∧ P.2 = 1 then -1 else 1

theorem pmat_conjT (P : Pauli) : (P.mat)ᴴ = psgn P • P.mat := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [psgn, Pauli.mat, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply])

theorem pauliOp_conjT (P : V → Pauli) : (pauliOp P)ᴴ = (∏ v, psgn (P v)) • pauliOp P := by
  unfold pauliOp
  rw [conjTranspose_tensorOp, ← tensorOp_smul]
  congr 1
  funext v
  exact pmat_conjT (P v)

theorem sgn_UM (P : V → Pauli) : UM (∏ v, psgn (P v)) := by
  have : ∀ v, UM (psgn (P v)) := by
    intro v; unfold UM psgn; split_ifs <;> simp
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp [UM_one]
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (this a).mul ih

theorem add_add_self (P' P : V → Pauli) : P' + P + P' = P := by
  have h : ∀ z : Fin 2 × Fin 2, z + z = 0 := by decide
  funext v
  simp only [Pi.add_apply]
  rw [add_comm (P' v) (P v), add_assoc, h, add_zero]

theorem conj_pauli_pauli (P' P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ pauliOp P' * pauliOp P * (pauliOp P')ᴴ = c • pauliOp P := by
  refine ⟨(∏ v, psgn (P' v)) * ((∏ v, psign (P' v) (P v)) * ∏ v, psign ((P' + P) v) (P' v)),
    mul_ne_zero (UM_ne_zero (sgn_UM P')) (mul_ne_zero (UM_ne_zero (psign_UM _ _))
      (UM_ne_zero (psign_UM _ _))), ?_⟩
  rw [pauliOp_conjT, Matrix.mul_smul, pauliOp_mul, Matrix.smul_mul, pauliOp_mul, add_add_self,
    smul_smul, smul_smul]
  congr 1; ring

def isCtrl : Gate V → Bool
  | .ctrl _ _ => true
  | _ => false

noncomputable def labB (g : Gate V) (P : V → Pauli) : V → Pauli := conjPauli (Gate.kraus z0 y0 g) P

theorem conjB_and_props (g : Gate V) (hg : GateOK g) (hb : BGate g) (P : V → Pauli) :
    (∀ (x : Record) (y : V → Fin 2), ∃ c : ℂ, c ≠ 0 ∧
      Gate.kraus x y g * pauliOp P * (Gate.kraus x y g)ᴴ = c • pauliOp (labB g P)) ∧
    (∀ v, v ∉ g.support → labB g P v = P v) ∧
    (isCtrl g = false → (∀ u ∈ g.support, P u = Pauli.I) → ∀ u ∈ g.support, labB g P u = Pauli.I) ∧
    (isCtrl g = true → labB g P = P) := by
  cases g with
  | prep q => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | meas q l => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | idle q =>
    have hl : labB (Gate.idle q) P = P := by
      unfold labB; apply conjPauli_eq one_ne_zero; simp [Gate.kraus]
    refine ⟨fun x y => ⟨1, one_ne_zero, ?_⟩, ?_, ?_, ?_⟩
    · rw [hl]; simp [Gate.kraus]
    · intro v _; rw [hl]
    · intro _ hP u hu; rw [hl]; exact hP u hu
    · intro h; simp [isCtrl] at h
  | u1 q U =>
    obtain ⟨c, hc, Q₀, h1, h2⟩ := conj_onQubit q U hg P
    have hl : labB (Gate.u1 q U) P = Function.update P q Q₀ := by
      unfold labB; exact conjPauli_eq hc h1
    refine ⟨fun x y => ⟨c, hc, ?_⟩, ?_, ?_, ?_⟩
    · rw [hl]; exact h1
    · intro v hv
      simp only [Gate.support, Finset.mem_singleton] at hv
      rw [hl, Function.update_of_ne hv]
    · intro _ hP u hu
      simp only [Gate.support, Finset.mem_singleton] at hu hP
      subst hu
      rw [hl, Function.update_self]
      exact h2 (hP u rfl)
    · intro h; simp [isCtrl] at h
  | u2 q₁ q₂ U =>
    obtain ⟨hq, hU⟩ := hg
    obtain ⟨c, hc, P', Q', h1, h2⟩ := conj_onPair hq U hU P
    have hl : labB (Gate.u2 q₁ q₂ U) P = Function.update (Function.update P q₁ P') q₂ Q' := by
      unfold labB; exact conjPauli_eq hc h1
    refine ⟨fun x y => ⟨c, hc, ?_⟩, ?_, ?_, ?_⟩
    · rw [hl]; exact h1
    · intro v hv
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [hl, Function.update_of_ne hv.2, Function.update_of_ne hv.1]
    · intro _ hP u hu
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hu hP
      obtain ⟨e1, e2⟩ := h2 (hP q₁ (Or.inl rfl)) (hP q₂ (Or.inr rfl))
      rw [hl]
      rcases hu with rfl | rfl
      · rw [Function.update_of_ne hq, Function.update_self, e1]
      · rw [Function.update_self, e2]
    · intro h; simp [isCtrl] at h
  | ctrl S U =>
    have key : ∀ x : Record, ∃ c : ℂ, c ≠ 0 ∧ U x * pauliOp P * (U x)ᴴ = c • pauliOp P := by
      intro x
      obtain ⟨hu, _, P', _, c, hc⟩ := hg x
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        have := hu
        rw [hc, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at this
        simp at this
      obtain ⟨s, hs, hs'⟩ := conj_pauli_pauli P' P
      refine ⟨c * star c * s, mul_ne_zero (mul_ne_zero hc0 (star_ne_zero.mpr hc0)) hs, ?_⟩
      rw [hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hs',
        smul_smul, smul_smul]
      congr 1; ring
    have hl : labB (Gate.ctrl S U) P = P := by
      unfold labB
      obtain ⟨c, hc, h⟩ := key z0
      exact conjPauli_eq hc h
    refine ⟨fun x y => ?_, ?_, ?_, fun _ => hl⟩
    · obtain ⟨c, hc, h⟩ := key x
      exact ⟨c, hc, by rw [hl]; exact h⟩
    · intro v _; rw [hl]
    · intro h; simp [isCtrl] at h

noncomputable def labL : List (Gate V) → (V → Pauli) → (V → Pauli)
  | [], P => P
  | g :: rest, P => labB g (labL rest P)

theorem conjL (gs : List (Gate V)) (hgs : ∀ g ∈ gs, GateOK g ∧ BGate g) (x : Record) (y : V → Fin 2)
    (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ (gs.map (Gate.kraus x y)).prod * pauliOp P * ((gs.map (Gate.kraus x y)).prod)ᴴ =
      c • pauliOp (labL gs P) := by
  induction gs with
  | nil => exact ⟨1, one_ne_zero, by simp [labL]⟩
  | cons g rest ih =>
    obtain ⟨cr, hcr, hr⟩ := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hg1, hg2⟩ := hgs g (List.mem_cons_self ..)
    obtain ⟨cg, hcg, hg⟩ := (conjB_and_props g hg1 hg2 (labL rest P)).1 x y
    refine ⟨cr * cg, mul_ne_zero hcr hcg, ?_⟩
    rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    calc Gate.kraus x y g * (rest.map (Gate.kraus x y)).prod * pauliOp P *
          (((rest.map (Gate.kraus x y)).prod)ᴴ * (Gate.kraus x y g)ᴴ)
        = Gate.kraus x y g * ((rest.map (Gate.kraus x y)).prod * pauliOp P *
          ((rest.map (Gate.kraus x y)).prod)ᴴ) * (Gate.kraus x y g)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = cr • (Gate.kraus x y g * pauliOp (labL rest P) * (Gate.kraus x y g)ᴴ) := by
          rw [hr, Matrix.mul_smul, Matrix.smul_mul]
      _ = (cr * cg) • pauliOp (labL (g :: rest) P) := by rw [hg, smul_smul]; rfl

theorem labL_props (gs : List (Gate V)) (hgs : ∀ g ∈ gs, GateOK g ∧ BGate g)
    (hdisj : gs.Pairwise (fun a b => Disjoint a.support b.support)) (P : V → Pauli) :
    (∀ v, (∀ g ∈ gs, v ∉ g.support) → labL gs P v = P v) ∧
    (∀ g ∈ gs, isCtrl g = false → (∀ u ∈ g.support, P u = Pauli.I) →
      ∀ u ∈ g.support, labL gs P u = Pauli.I) ∧
    (∀ g ∈ gs, isCtrl g = true → ∀ u ∈ g.support, labL gs P u = P u) := by
  induction gs with
  | nil => exact ⟨fun v _ => rfl, fun g hg => absurd hg (by simp), fun g hg => absurd hg (by simp)⟩
  | cons g rest ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨r1, r2, r3⟩ := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) hdisj.2
    obtain ⟨hg1, hg2⟩ := hgs g (List.mem_cons_self ..)
    obtain ⟨_, p1, p2, p3⟩ := conjB_and_props g hg1 hg2 (labL rest P)
    have hout : ∀ u ∈ g.support, ∀ h ∈ rest, u ∉ h.support := fun u hu h hh hu' =>
      Finset.disjoint_left.mp (hdisj.1 h hh) hu hu'
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      show labB g (labL rest P) v = P v
      rw [p1 v (hv g (List.mem_cons_self ..)), r1 v (fun h hh => hv h (List.mem_cons_of_mem _ hh))]
    · intro g' hg' hc hP u hu
      show labB g (labL rest P) u = Pauli.I
      rcases List.mem_cons.mp hg' with rfl | hg''
      · apply p2 hc _ u hu
        intro u' hu'
        rw [r1 u' (hout u' hu')]
        exact hP u' hu'
      · have hu' : u ∉ g.support := fun hug =>
          Finset.disjoint_left.mp (hdisj.1 g' hg'') hug hu
        rw [p1 u hu']
        exact r2 g' hg'' hc hP u hu
    · intro g' hg' hc u hu
      show labB g (labL rest P) u = P u
      rcases List.mem_cons.mp hg' with rfl | hg''
      · rw [p3 hc, r1 u (hout u hu)]
      · have hu' : u ∉ g.support := fun hug =>
          Finset.disjoint_left.mp (hdisj.1 g' hg'') hug hu
        rw [p1 u hu', r3 g' hg'' hc u hu]

/-! ## Light-cone cells of a unitary layer -/

noncomputable def cellOf (gs : List (Gate V)) (v : V) : Finset V :=
  match gs.find? (fun g => decide (v ∈ g.support)) with
  | some g => if isCtrl g then {v} else g.support
  | none => {v}

theorem find_eq {gs : List (Gate V)} (hd : gs.Pairwise (fun a b => Disjoint a.support b.support))
    {g : Gate V} (hg : g ∈ gs) {u : V} (hu : u ∈ g.support) :
    gs.find? (fun h => decide (u ∈ h.support)) = some g := by
  have hsome : (gs.find? (fun h => decide (u ∈ h.support))).isSome := by
    rw [List.find?_isSome]; exact ⟨g, hg, by simp [hu]⟩
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.mem_of_find?_eq_some hg'
  have hp := List.find?_some hg'
  simp only [decide_eq_true_eq] at hp
  rw [hg', unique_mem hd hmem hg hp hu]

theorem bgate_card (g : Gate V) (hg : BGate g) (hc : isCtrl g = false) : g.support.card ≤ 2 := by
  cases g with
  | idle q => simp [Gate.support]
  | u1 q U => simp [Gate.support]
  | u2 q₁ q₂ U => exact Finset.card_le_two
  | prep q => rcases hg with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | meas q l => rcases hg with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | ctrl S U => simp [isCtrl] at hc

theorem cell_mem (gs : List (Gate V)) (v : V) : v ∈ cellOf gs v := by
  unfold cellOf
  split
  · rename_i g hg
    split_ifs
    · simp
    · have := List.find?_some hg; simpa using this
  · simp

theorem cell_card (gs : List (Gate V)) (hgs : ∀ g ∈ gs, GateOK g ∧ BGate g) (v : V) :
    (cellOf gs v).card ≤ 2 := by
  unfold cellOf
  split
  · rename_i g hg
    split_ifs with hc
    · simp
    · exact bgate_card g (hgs g (List.mem_of_find?_eq_some hg)).2 (by simpa using hc)
  · simp

theorem cell_eq (gs : List (Gate V)) (hd : gs.Pairwise (fun a b => Disjoint a.support b.support))
    (v u : V) (hu : u ∈ cellOf gs v) : cellOf gs u = cellOf gs v := by
  unfold cellOf at hu
  split at hu
  · rename_i g hg
    split_ifs at hu with hc
    · rw [Finset.mem_singleton] at hu; rw [hu]
    · have hgm := List.mem_of_find?_eq_some hg
      unfold cellOf
      rw [find_eq hd hgm hu, hg]
      simp only [if_neg hc]
  · rw [Finset.mem_singleton] at hu; rw [hu]

theorem cell_lc (gs : List (Gate V)) (hgs : ∀ g ∈ gs, GateOK g ∧ BGate g)
    (hd : gs.Pairwise (fun a b => Disjoint a.support b.support)) (P : V → Pauli) (v : V)
    (hv : labL gs P v ≠ Pauli.I) : ∃ u ∈ cellOf gs v, P u ≠ Pauli.I := by
  obtain ⟨i1, i2, i3⟩ := labL_props gs hgs hd P
  unfold cellOf
  split
  · rename_i g hg
    have hgm := List.mem_of_find?_eq_some hg
    have hvg : v ∈ g.support := by have := List.find?_some hg; simpa using this
    split_ifs with hc
    · refine ⟨v, Finset.mem_singleton_self v, ?_⟩
      rw [← i3 g hgm hc v hvg]; exact hv
    · by_contra hcon
      push Not at hcon
      exact hv (i2 g hgm (by simpa using hc) hcon v hvg)
  · rename_i hnone
    refine ⟨v, Finset.mem_singleton_self v, ?_⟩
    rw [← i1 v ?_]; · exact hv
    intro g hg hvg
    have := List.find?_eq_none.mp hnone g hg
    simp [hvg] at this

/-! ## Local stochasticity of transformed noise -/

theorem ls_comp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {D D' : ℕ} (F' : Ω → Fault D' V)
    (p : ℝ) (hF : IsLocalStochastic μ F' p) (pos : Fin D → Fin D') (hpos : Function.Injective pos) :
    IsLocalStochastic μ (fun ω t => F' ω (pos t)) p := by
  refine ⟨(measurable_of_countable (fun (G : Fault D' V) (t : Fin D) => G (pos t))).comp hF.1,
    fun W => ?_⟩
  have hinj : Set.InjOn (fun w : Fin D × V => (pos w.1, w.2)) (W : Set (Fin D × V)) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (hpos hab.1) hab.2
  have h := hF.2 (W.image fun w => (pos w.1, w.2))
  rw [Finset.card_image_of_injOn hinj] at h
  refine le_trans (measure_mono ?_) h
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  intro u hu
  rw [Finset.mem_image] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  have := hω hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
  exact this

theorem ls_cells {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {D D' : ℕ}
    (F' : Ω → Fault D' V) (p : ℝ) (hp0 : 0 ≤ p) (hF : IsLocalStochastic μ F' p)
    (pos : Fin D → Fin D') (hpos : Function.Injective pos) (cell : Fin D → V → Finset V)
    (hc1 : ∀ t v, v ∈ cell t v) (hc2 : ∀ t v, (cell t v).card ≤ 2)
    (hc3 : ∀ t v u, u ∈ cell t v → cell t u = cell t v)
    (lab : Fin D → (V → Pauli) → (V → Pauli))
    (hlc : ∀ t P v, lab t P v ≠ Pauli.I → ∃ u ∈ cell t v, P u ≠ Pauli.I) :
    IsLocalStochastic μ (fun ω t => lab t (F' ω (pos t))) (Real.sqrt (2 * p)) := by
  refine ⟨(measurable_of_countable (fun (G : Fault D' V) (t : Fin D) => lab t (G (pos t)))).comp
    hF.1, fun W => ?_⟩
  show μ {ω | W ⊆ Fault.supp (fun t => lab t (F' ω (pos t)))} ≤ _
  by_cases hq2 : 1 < 2 * p
  · calc μ _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * p) ^ W.card) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply one_le_pow₀
          rw [Real.one_le_sqrt]; exact hq2.le
  push Not at hq2
  set GS : Finset (Fin D × Finset V) := W.image (fun w => (w.1, cell w.1 w.2)) with hGS
  have hGSmem : ∀ tc ∈ GS, ∃ w ∈ W, tc = (w.1, cell w.1 w.2) := by
    intro tc htc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp htc
    exact ⟨w, hw, rfl⟩
  set Cs := GS.pi (fun tc => tc.2) with hCs
  let T : ((tc : Fin D × Finset V) → tc ∈ GS → V) → Finset (Fin D' × V) := fun c =>
    GS.attach.image (fun x => (pos x.1.1, c x.1 x.2))
  have hTcard : ∀ c ∈ Cs, GS.card ≤ (T c).card := by
    intro c hc
    rw [← Finset.card_attach (s := GS)]
    apply le_of_eq
    symm
    apply Finset.card_image_of_injective
    intro x1 x2 h12
    simp only [Prod.mk.injEq] at h12
    have ht : x1.1.1 = x2.1.1 := hpos h12.1
    have hm1 : c x1.1 x1.2 ∈ x1.1.2 := Finset.mem_pi.mp hc x1.1 x1.2
    have hm2 : c x2.1 x2.2 ∈ x2.1.2 := Finset.mem_pi.mp hc x2.1 x2.2
    obtain ⟨w1, _, hw1⟩ := hGSmem x1.1 x1.2
    obtain ⟨w2, _, hw2⟩ := hGSmem x2.1 x2.2
    have e1 : x1.1.2 = cell x1.1.1 w1.2 := by rw [hw1]
    have e2 : x2.1.2 = cell x2.1.1 w2.2 := by rw [hw2]
    have hu1 : c x1.1 x1.2 ∈ cell x1.1.1 w1.2 := e1 ▸ hm1
    have hu2 : c x1.1 x1.2 ∈ cell x2.1.1 w2.2 := by rw [h12.2]; exact e2 ▸ hm2
    apply Subtype.ext
    apply Prod.ext ht
    rw [e1, e2, ← hc3 _ _ _ hu1, ← hc3 _ _ _ hu2, ht]
  have hEsub : {ω | W ⊆ Fault.supp (fun t => lab t (F' ω (pos t)))} ⊆
      ⋃ c ∈ Cs, {ω | T c ⊆ (F' ω).supp} := by
    intro ω hω
    have hch : ∀ tc (htc : tc ∈ GS), ∃ u ∈ tc.2, F' ω (pos tc.1) u ≠ Pauli.I := by
      intro tc htc
      obtain ⟨w, hw, rfl⟩ := hGSmem tc htc
      have := hω hw
      simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hlc w.1 _ w.2 this
    choose c hc1' hc2' using hch
    rw [Set.mem_iUnion₂]
    refine ⟨c, Finset.mem_pi.mpr hc1', ?_⟩
    intro u hu
    simp only [T, Finset.mem_image, Finset.mem_attach, true_and] at hu
    obtain ⟨x, rfl⟩ := hu
    simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc2' x.1 x.2
  have hterm : ∀ c ∈ Cs, μ {ω | T c ⊆ (F' ω).supp} ≤ ENNReal.ofReal (p ^ GS.card) := by
    intro c hc
    calc μ {ω | T c ⊆ (F' ω).supp} ≤ ENNReal.ofReal (p ^ (T c).card) := hF.2 (T c)
      _ ≤ ENNReal.ofReal (p ^ GS.card) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hp0 (by linarith) (hTcard c hc))
  have hCscard : (Cs.card : ℝ) ≤ (2 : ℝ) ^ GS.card := by
    rw [hCs, Finset.card_pi]
    push_cast
    calc (∏ tc ∈ GS, ((tc.2.card : ℕ) : ℝ)) ≤ ∏ _tc ∈ GS, (2 : ℝ) := by
          apply Finset.prod_le_prod (fun tc _ => by positivity)
          intro tc htc
          obtain ⟨w, _, rfl⟩ := hGSmem tc htc
          exact_mod_cast hc2 w.1 w.2
      _ = (2 : ℝ) ^ GS.card := by rw [Finset.prod_const]
  have hWcard : W.card ≤ 2 * GS.card := by
    have hsub : W ⊆ GS.biUnion (fun tc => tc.2.image (fun u => (tc.1, u))) := by
      intro w hw
      rw [Finset.mem_biUnion]
      refine ⟨(w.1, cell w.1 w.2), Finset.mem_image_of_mem _ hw, ?_⟩
      rw [Finset.mem_image]
      exact ⟨w.2, hc1 w.1 w.2, rfl⟩
    calc W.card ≤ (GS.biUnion (fun tc => tc.2.image (fun u => (tc.1, u)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ tc ∈ GS, (tc.2.image (fun u => (tc.1, u))).card := Finset.card_biUnion_le
      _ ≤ ∑ _tc ∈ GS, 2 := by
          apply Finset.sum_le_sum
          intro tc htc
          obtain ⟨w, _, rfl⟩ := hGSmem tc htc
          exact le_trans Finset.card_image_le (hc2 w.1 w.2)
      _ = 2 * GS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsq : 0 ≤ Real.sqrt (2 * p) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (2 * p) ≤ 1 := by rw [Real.sqrt_le_one]; exact hq2
  calc μ {ω | W ⊆ Fault.supp (fun t => lab t (F' ω (pos t)))}
      ≤ μ (⋃ c ∈ Cs, {ω | T c ⊆ (F' ω).supp}) := measure_mono hEsub
    _ ≤ ∑ c ∈ Cs, μ {ω | T c ⊆ (F' ω).supp} := measure_biUnion_finset_le Cs _
    _ ≤ ∑ _c ∈ Cs, ENNReal.ofReal (p ^ GS.card) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Cs.card : ℝ) * p ^ GS.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * p) ^ GS.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hCscard (by positivity)
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * p) ^ W.card) := by
        apply ENNReal.ofReal_le_ofReal
        calc (2 * p) ^ GS.card = Real.sqrt (2 * p) ^ (2 * GS.card) := by
              rw [pow_mul, Real.sq_sqrt (by linarith)]
          _ ≤ Real.sqrt (2 * p) ^ W.card := pow_le_pow_of_le_one hsq hsq1 hWcard

/-! ## The noisy Kraus operator of the alternating circuit -/

theorem bkraus_mem (g : Gate V) (hg : GateOK g) (hb : BGate g) (x : Record) (y : V → Fin 2) :
    Gate.kraus x y g ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  cases g with
  | idle q => exact Submonoid.one_mem _
  | u1 q U => exact onQubit_mem q U hg.1
  | u2 q₁ q₂ U => exact onPair_mem hg.1 U hg.2.1
  | ctrl S U => exact (hg x).1
  | prep q => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | meas q l => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h

theorem bkraus_indep (g : Gate V) (hb : BGate g) (x : Record) (y y' : V → Fin 2) :
    Gate.kraus x y g = Gate.kraus x y' g := by
  cases g with
  | prep q => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | meas q l => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | _ => rfl

theorem layerB_mem (L : List (Gate V)) (hok : ∀ g ∈ L, GateOK g) (x : Record) (y : V → Fin 2) :
    layerKraus (splitB L) x y ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  unfold layerKraus
  apply Submonoid.list_prod_mem
  intro M hM
  rw [List.mem_map] at hM
  obtain ⟨g, hg, rfl⟩ := hM
  obtain ⟨h1, h2⟩ := splitB_gate L hok g hg
  exact bkraus_mem g h1 h2 x y

theorem layerB_indep (L : List (Gate V)) (hok : ∀ g ∈ L, GateOK g) (x : Record) (y y' : V → Fin 2) :
    layerKraus (splitB L) x y = layerKraus (splitB L) x y' := by
  unfold layerKraus
  congr 1
  apply List.map_congr_left
  intro g hg
  exact bkraus_indep g (splitB_gate L hok g hg).2 x y y'

theorem pair_rel (L : List (Gate V)) (hL : LayerOK L) (x : Record) (y0 y1 : V → Fin 2)
    (P0 P1 : V → Pauli) :
    ∃ c, UM c ∧ (pauliOp P1 * layerKraus (splitB L) x y1) * (pauliOp P0 * layerKraus (splitA L) x y0) =
      c • (pauliOp (P1 + labL (splitB L) P0) * layerKraus L x y0) := by
  obtain ⟨hdisj, hcov, hok⟩ := hL
  have hBg : ∀ g ∈ splitB L, GateOK g ∧ BGate g := splitB_gate L hok
  set KB' := layerKraus (splitB L) x y0 with hKB'
  have hy : layerKraus (splitB L) x y1 = KB' := layerB_indep L hok x y1 y0
  have hK : KB' ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layerB_mem L hok x y0
  have hK' : KB'ᴴ * KB' = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
  obtain ⟨c₁, hc₁, h1⟩ := conjL (splitB L) hBg x y0 P0
  have h1' : KB' * pauliOp P0 * KB'ᴴ = c₁ • pauliOp (labL (splitB L) P0) := h1
  have hUM : UM c₁ := UM_of_conj hK h1'
  refine ⟨c₁ * ∏ v, psign (P1 v) (labL (splitB L) P0 v), hUM.mul (psign_UM _ _), ?_⟩
  rw [hy, layer_split L hdisj hok x y0]
  calc pauliOp P1 * KB' * (pauliOp P0 * layerKraus (splitA L) x y0)
      = pauliOp P1 * (KB' * pauliOp P0 * KB'ᴴ) * (KB' * layerKraus (splitA L) x y0) := by
        calc pauliOp P1 * KB' * (pauliOp P0 * layerKraus (splitA L) x y0)
            = pauliOp P1 * KB' * pauliOp P0 * (KB'ᴴ * KB') * layerKraus (splitA L) x y0 := by
              rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
    _ = (c₁ * ∏ v, psign (P1 v) (labL (splitB L) P0 v)) •
        (pauliOp (P1 + labL (splitB L) P0) * (KB' * layerKraus (splitA L) x y0)) := by
        rw [h1', Matrix.mul_smul, Matrix.smul_mul, pauliOp_mul, Matrix.smul_mul, smul_smul]

theorem KR_alt (Ls : List (List (Gate V))) (hLs : ∀ L ∈ Ls, LayerOK L) (f : ℕ → V → Pauli)
    (y : ℕ → V → Fin 2) (x : Record) :
    ∃ c, UM c ∧ KR (altList Ls) f y x =
      c • KR Ls (fun t => f (2 * t + 1) + labL (splitB (Ls.getD t [])) (f (2 * t)))
        (fun t => y (2 * t)) x := by
  induction Ls generalizing f y with
  | nil => exact ⟨1, UM_one, by simp [altList, KR_nil]⟩
  | cons L Ls ih =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih (fun L' hL' => hLs L' (List.mem_cons_of_mem _ hL'))
      (fun s => f (s + 1 + 1)) (fun s => y (s + 1 + 1))
    obtain ⟨c₂, hc₂, h₂⟩ := pair_rel L (hLs L (List.mem_cons_self ..)) x (y 0) (y 1) (f 0) (f 1)
    refine ⟨c₁ * c₂, hc₁.mul hc₂, ?_⟩
    rw [altList_cons, KR_cons, KR_cons, h₁, KR_cons]
    have eF : (fun t => f (2 * t + 1 + 1 + 1) + labL (splitB (Ls.getD t [])) (f (2 * t + 1 + 1))) =
        (fun t => (fun t => f (2 * t + 1) + labL (splitB ((L :: Ls).getD t [])) (f (2 * t))) (t + 1)) := by
      funext t
      simp only [List.getD_cons_succ]
      rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    have eY : (fun t => y (2 * t + 1 + 1)) = (fun t => (fun t => y (2 * t)) (t + 1)) := by
      funext t; simp only; rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    beta_reduce
    rw [eF, eY]
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.zero_add]
    simp only [Matrix.smul_mul, Matrix.mul_assoc, smul_mul_assoc, mul_assoc]
    rw [← Matrix.mul_assoc (pauliOp (f 1)), ← Matrix.mul_assoc (pauliOp (f 1) * _)]
    rw [show pauliOp (f 1) * layerKraus (splitB L) x (y 1) * pauliOp (f 0) * layerKraus (splitA L) x (y 0) =
      (pauliOp (f 1) * layerKraus (splitB L) x (y 1)) * (pauliOp (f 0) * layerKraus (splitA L) x (y 0))
      by simp only [Matrix.mul_assoc]]
    rw [h₂, Matrix.mul_smul, smul_smul]

/-! ## The alternating circuit is a well-formed Clifford circuit -/

theorem meas_none_of_not_pmi (g : Gate V) (h : isPMI g = false) : g.measLabel? = none := by
  cases g <;> simp_all [isPMI, Gate.measLabel?]

theorem idles_filterMap (g : Gate V) : (idles g).filterMap Gate.measLabel? = [] := by
  unfold idles
  rw [List.filterMap_map]
  apply List.filterMap_eq_nil_iff.mpr
  intro a _; rfl

theorem splitA_filterMap (L : List (Gate V)) :
    (splitA L).filterMap Gate.measLabel? = L.filterMap Gate.measLabel? := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    simp only [splitA, List.flatMap_cons, List.filterMap_append] at ih ⊢
    rw [ih]
    by_cases hp : isPMI g = true
    · rw [if_pos hp, show g :: L = [g] ++ L from rfl, List.filterMap_append]
    · rw [if_neg hp, idles_filterMap, List.nil_append, List.filterMap_cons,
        meas_none_of_not_pmi g (by simpa using hp)]

theorem splitB_filterMap (L : List (Gate V)) : (splitB L).filterMap Gate.measLabel? = [] := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    simp only [splitB, List.flatMap_cons, List.filterMap_append] at ih ⊢
    rw [ih, List.append_nil]
    by_cases hp : isPMI g = true
    · rw [if_pos hp, idles_filterMap]
    · rw [if_neg hp, List.filterMap_cons, meas_none_of_not_pmi g (by simpa using hp)]; rfl

theorem altList_filterMap (Ls : List (List (Gate V))) :
    (altList Ls).flatten.filterMap Gate.measLabel? = Ls.flatten.filterMap Gate.measLabel? := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    rw [altList_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons, List.filterMap_append,
      List.filterMap_append, List.filterMap_append, ih, splitA_filterMap, splitB_filterMap,
      List.nil_append]

theorem alt_measLabelList (C : Circuit V) : (alt C).measLabelList = C.measLabelList := by
  unfold Circuit.measLabelList
  exact altList_filterMap C.layers

theorem alt_measLabels (C : Circuit V) : (alt C).measLabels = C.measLabels := by
  unfold Circuit.measLabels; rw [alt_measLabelList]

theorem altList_take (Ls : List (List (Gate V))) (t : ℕ) :
    (altList Ls).take (2 * t) = altList (Ls.take t) := by
  induction Ls generalizing t with
  | nil => simp [altList]
  | cons L Ls ih =>
    cases t with
    | zero => simp [altList]
    | succ t =>
      rw [altList_cons, show 2 * (t + 1) = 2 * t + 1 + 1 by ring, List.take_succ_cons,
        List.take_succ_cons, ih, List.take_succ_cons, altList_cons]

theorem labelsBefore_sub (C : Circuit V) (t : ℕ) :
    C.labelsBefore t ⊆ (alt C).labelsBefore (2 * t + 1) := by
  intro l hl
  unfold Circuit.labelsBefore at hl ⊢
  rw [List.mem_toFinset] at hl ⊢
  rw [← altList_filterMap, ← altList_take] at hl
  have hpre : (altList C.layers).take (2 * t) <+: (altList C.layers).take (2 * t + 1) := by
    rw [show (altList C.layers).take (2 * t) = ((altList C.layers).take (2 * t + 1)).take (2 * t) by
      rw [List.take_take]; congr 1; omega]
    exact List.take_prefix _ _
  exact ((hpre.flatten).sublist.filterMap _).subset hl

theorem alt_prep_even (C : Circuit V) (t : ℕ) (v : V) :
    (alt C).IsPrepAt (2 * t) v ↔ C.IsPrepAt t v := by
  unfold Circuit.IsPrepAt
  rw [alt_even, mem_splitA]
  constructor
  · rintro ⟨g, hg, ⟨_, h⟩ | ⟨_, h⟩⟩
    · rw [h]; exact hg
    · obtain ⟨w, _, hw⟩ := mem_idles.mp h; cases hw
  · intro h; exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩

theorem alt_prep_odd (C : Circuit V) (t : ℕ) (v : V) : ¬ (alt C).IsPrepAt (2 * t + 1) v := by
  unfold Circuit.IsPrepAt
  rw [alt_odd, mem_splitB]
  rintro ⟨g, hg, ⟨h1, h2⟩ | ⟨_, h⟩⟩
  · subst h2; simp [isPMI] at h1
  · obtain ⟨w, _, hw⟩ := mem_idles.mp h; cases hw

theorem layerOK_of (C : Circuit V) (hC : C.IsCliffordCircuit) (t : ℕ) (ht : t < C.depth) :
    LayerOK (C.layerAt t) := by
  obtain ⟨⟨hwf, _⟩, hcl⟩ := hC
  obtain ⟨⟨h1, h2⟩, h3⟩ := hwf t ht
  refine ⟨h1, h2, fun g hg => ?_⟩
  have hw := h3 g hg
  have hc := hcl t g hg
  cases g with
  | idle q => trivial
  | prep q => trivial
  | meas q l => trivial
  | u1 q U => exact hc
  | u2 q₁ q₂ U => exact ⟨hw.1, hc⟩
  | ctrl S U =>
    intro x
    exact ⟨(hw.1 x).1, (hw.1 x).2, hc x⟩

theorem alt_clifford (C : Circuit V) (hC : C.IsCliffordCircuit) : (alt C).IsCliffordCircuit := by
  have hC' := hC
  obtain ⟨⟨hwf, hnd⟩, hcl⟩ := hC
  refine ⟨⟨fun s hs => ?_, by rw [alt_measLabelList]; exact hnd⟩, fun s g hg => ?_⟩
  · rw [alt_depth] at hs
    rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · have ht : t < C.depth := by omega
      obtain ⟨⟨h1, h2⟩, h3⟩ := hwf t ht
      rw [alt_even]
      refine ⟨⟨splitA_pairwise _ h1, splitA_cover _ h2⟩, fun g hg => ?_⟩
      obtain ⟨g', hg', h | h⟩ := mem_splitA.mp hg
      · obtain ⟨hp, rfl⟩ := h
        cases g <;> simp_all [isPMI, Circuit.gateWF]
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
    · have ht : t < C.depth := by omega
      obtain ⟨⟨h1, h2⟩, h3⟩ := hwf t ht
      rw [alt_odd]
      refine ⟨⟨splitB_pairwise _ h1, splitB_cover _ h2⟩, fun g hg => ?_⟩
      obtain ⟨g', hg', h | h⟩ := mem_splitB.mp hg
      · obtain ⟨hp, rfl⟩ := h
        have hw := h3 g hg'
        cases g with
        | idle q => trivial
        | prep q => trivial
        | meas q l => trivial
        | u1 q U => exact hw
        | u2 q₁ q₂ U => exact hw
        | ctrl S U =>
          refine ⟨hw.1, fun x y hxy => hw.2 x y fun l hl => hxy l (labelsBefore_sub C t hl)⟩
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
  · rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · rw [alt_even] at hg
      obtain ⟨g', hg', h | h⟩ := mem_splitA.mp hg
      · obtain ⟨_, rfl⟩ := h; exact hcl t g hg'
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
    · rw [alt_odd] at hg
      obtain ⟨g', hg', h | h⟩ := mem_splitB.mp hg
      · obtain ⟨_, rfl⟩ := h; exact hcl t g hg'
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial

theorem alt_alternating (C : Circuit V) : (alt C).IsAlternatingForm := by
  intro s _
  rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
  · refine ⟨fun _ g hg => ?_, fun hodd => absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul t))⟩
    rw [alt_even] at hg
    obtain ⟨g', hg', h | h⟩ := mem_splitA.mp hg
    · obtain ⟨hp, rfl⟩ := h
      cases g <;> simp_all [isPMI, Gate.IsPrepMeasIdle]
    · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
  · refine ⟨fun hev => absurd hev (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one t)), fun _ g hg => ?_⟩
    rw [alt_odd] at hg
    obtain ⟨g', hg', h | h⟩ := mem_splitB.mp hg
    · obtain ⟨hp, rfl⟩ := h
      cases g <;> simp_all [isPMI, Gate.IsUnitaryGate]
    · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial

/-! ## The fault on `C` and the channel identity -/

theorem lt2 (C : Circuit V) (t : ℕ) (ht : t < C.depth) : 2 * t < (alt C).depth := by
  rw [alt_depth]; omega

theorem lt2' (C : Circuit V) (t : ℕ) (ht : t < C.depth) : 2 * t + 1 < (alt C).depth := by
  rw [alt_depth]; omega

noncomputable def Fcon (C : Circuit V) (F' : Fault (alt C).depth V) : Fault C.depth V :=
  fun t => F' ⟨2 * t.val + 1, lt2' C t.val t.isLt⟩ +
    labL (splitB (C.layerAt t.val)) (F' ⟨2 * t.val, lt2 C t.val t.isLt⟩)

theorem layers_ok (C : Circuit V) (hC : C.IsCliffordCircuit) : ∀ L ∈ C.layers, LayerOK L := by
  intro L hL
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hL
  have := layerOK_of C hC i hi
  unfold Circuit.layerAt at this
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem kraus_rel (C : Circuit V) (hC : C.IsCliffordCircuit) (F' : Fault (alt C).depth V)
    (X : Record) (y' : Fin (alt C).depth → V → Fin 2) :
    ∃ c, UM c ∧ (alt C).noisyKraus F' X y' =
      c • C.noisyKraus (Fcon C F') X (fun t => y' ⟨2 * t.val, lt2 C t.val t.isLt⟩) := by
  obtain ⟨c, hc, h⟩ := KR_alt C.layers (layers_ok C hC) (InflK.extF F') (InflK.extY y') X
  refine ⟨c, hc, ?_⟩
  rw [InflK.noisyKraus_eq (alt C) F' X y', InflK.noisyKraus_eq C _ X _]
  have e1 : KR (alt C).layers (InflK.extF F') (InflK.extY y') X =
      KR (altList C.layers) (InflK.extF F') (InflK.extY y') X := rfl
  rw [e1, h]
  apply congrArg (c • ·)
  apply KR_congr
  · intro s hs
    have hs' : s < C.depth := hs
    rw [show InflK.extF (Fcon C F') s = Fcon C F' ⟨s, hs'⟩ from dif_pos hs']
    simp only [InflK.extF, dif_pos (lt2' C s hs'), dif_pos (lt2 C s hs'), Fcon]
    rfl
  · intro s hs
    have hs' : s < C.depth := hs
    rw [show InflK.extY (fun t : Fin C.depth => y' ⟨2 * t.val, lt2 C t.val t.isLt⟩) s =
      y' ⟨2 * s, lt2 C s hs'⟩ from dif_pos hs']
    exact dif_pos (lt2 C s hs')

open Classical in
theorem branch_alt (C : Circuit V) (hC : C.IsCliffordCircuit) (F' : Fault (alt C).depth V)
    (X : Record) (ρ : Op V) :
    (∑ y' : Fin (alt C).depth → V → Fin 2,
      if (∀ s v, y' s v ≠ 0 → (alt C).IsPrepAt s v) then conj ((alt C).noisyKraus F' X y') ρ
      else 0) =
    ∑ y : Fin C.depth → V → Fin 2,
      if (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) then conj (C.noisyKraus (Fcon C F') X y) ρ else 0 := by
  let yR : (Fin (alt C).depth → V → Fin 2) → (Fin C.depth → V → Fin 2) :=
    fun y' t => y' ⟨2 * t.val, lt2 C t.val t.isLt⟩
  have step1 : ∀ y' : Fin (alt C).depth → V → Fin 2,
      (if (∀ s v, y' s v ≠ 0 → (alt C).IsPrepAt s v) then conj ((alt C).noisyKraus F' X y') ρ
        else 0) =
      (if (∀ s v, y' s v ≠ 0 → (alt C).IsPrepAt s v) then
        conj (C.noisyKraus (Fcon C F') X (yR y')) ρ else 0) := by
    intro y'
    obtain ⟨c, hc, h⟩ := kraus_rel C hC F' X y'
    rw [h, conj_UM hc]
  rw [Finset.sum_congr rfl fun y' _ => step1 y']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hD := alt_depth C
  let yE : (Fin C.depth → V → Fin 2) → (Fin (alt C).depth → V → Fin 2) := fun y s =>
    if h : s.val % 2 = 0 then y ⟨s.val / 2, by have := s.isLt; omega⟩ else fun _ => 0
  apply Finset.sum_bij' (fun y' _ => yR y') (fun y _ => yE y)
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    intro t v hne
    exact (alt_prep_even C t.val v).mp (hy' ⟨2 * t.val, lt2 C t.val t.isLt⟩ v hne)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro s v hne
    simp only [yE] at hne
    split_ifs at hne with hev
    · have := hy _ v hne
      have e : 2 * (s.val / 2) = s.val := by omega
      rw [← e]
      exact (alt_prep_even C _ v).mpr this
    · exact absurd rfl hne
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    funext s v
    simp only [yE, yR]
    split_ifs with hev
    · congr 1
      apply Fin.ext
      simp only
      omega
    · by_contra hne
      have := hy' s v (Ne.symm hne)
      obtain ⟨k, hk⟩ : ∃ k, s.val = 2 * k + 1 := ⟨s.val / 2, by omega⟩
      rw [hk] at this
      exact alt_prep_odd C k v this
  · intro y _
    funext t v
    simp only [yE, yR]
    rw [dif_pos (by omega)]
    congr 2
    first
    | omega
    | (apply Fin.ext; simp only; omega)
  · intro y' _
    rfl

theorem channel_alt (C : Circuit V) (hC : C.IsCliffordCircuit) (F' : Fault (alt C).depth V) :
    C.noisyChannel (Fcon C F') =
      restrictChannel (Function.Embedding.refl V) ((alt C).noisyChannel F') := by
  funext ρ
  rw [restrict_refl]
  have hlab := alt_measLabels C
  let e : ((alt C).measLabels → Fin 2) ≃ (C.measLabels → Fin 2) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight (fun l => by rw [hlab])) (Equiv.refl _)
  have hext : ∀ x', (alt C).extLabels x' = C.extLabels (e x') := by
    intro x'
    funext l
    unfold Circuit.extLabels
    by_cases h : l ∈ C.measLabels
    · have h' : l ∈ (alt C).measLabels := by rw [hlab]; exact h
      rw [dif_pos h', dif_pos h]
      rfl
    · have h' : l ∉ (alt C).measLabels := by rw [hlab]; exact h
      rw [dif_neg h', dif_neg h]
  unfold Circuit.noisyChannel Circuit.noisyBranch
  symm
  rw [Finset.sum_congr rfl fun x' _ => branch_alt C hC F' ((alt C).extLabels x') ρ]
  simp only [hext]
  exact Fintype.sum_equiv e _ _ (fun x' => rfl)

end Alt


namespace Cl

open Matrix CP L512 InflK Alt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Paulis commute with operators on disjoint qubits -/

theorem tensorOp_supp_comm (G : V → Matrix (Fin 2) (Fin 2) ℂ) (S : Finset V) (A : Op V)
    (hG : ∀ v ∈ S, G v = 1) (hA : IsSupportedOn S A) : tensorOp G * A = A * tensorOp G := by
  obtain ⟨B, hB⟩ := hA
  ext i k
  simp only [Matrix.mul_apply, tensorOp, Matrix.of_apply]
  set j1 : V → Fin 2 := fun v => if v ∈ S then i v else k v with hj1
  set j2 : V → Fin 2 := fun v => if v ∈ S then k v else i v with hj2
  have hprod1 : ∏ v, G v (i v) (j1 v) = ∏ v, (if v ∈ S then 1 else G v (i v) (k v)) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [hj1, hv, hG v hv]
    · simp [hj1, hv]
  have hprod2 : ∏ v, G v (j2 v) (k v) = ∏ v, (if v ∈ S then 1 else G v (i v) (k v)) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [hj2, hv, hG v hv]
    · simp [hj2, hv]
  rw [Finset.sum_eq_single j1, Finset.sum_eq_single j2]
  · rw [hprod1, hprod2, hB, hB]
    have c1 : (∀ v, v ∉ S → j1 v = k v) := fun v hv => by simp [hj1, hv]
    have c2 : (∀ v, v ∉ S → i v = j2 v) := fun v hv => by simp [hj2, hv]
    rw [if_pos c1, if_pos c2]
    have e1 : (fun v : S => j1 v.1) = fun v : S => i v.1 := by funext v; simp [hj1, v.2]
    have e2 : (fun v : S => j2 v.1) = fun v : S => k v.1 := by funext v; simp [hj2, v.2]
    rw [e1, e2]; ring
  · intro j _ hj
    rw [hB]
    by_cases hc : ∀ v, v ∉ S → i v = j v
    · rw [if_pos hc]
      have : ∃ v ∈ S, j v ≠ k v := by
        by_contra hcon; push Not at hcon; apply hj; funext v
        by_cases hv : v ∈ S
        · simp [hj2, hv, hcon v hv]
        · simp [hj2, hv, hc v hv]
      obtain ⟨v, hv, hne⟩ := this
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      rw [hG v hv, Matrix.one_apply_ne hne]
    · rw [if_neg hc, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [hB]
    by_cases hc : ∀ v, v ∉ S → j v = k v
    · rw [if_pos hc]
      have : ∃ v ∈ S, i v ≠ j v := by
        by_contra hcon; push Not at hcon; apply hj; funext v
        by_cases hv : v ∈ S
        · simp [hj1, hv, hcon v hv]
        · simp [hj1, hv, hc v hv]
      obtain ⟨v, hv, hne⟩ := this
      apply mul_eq_zero_of_left
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      rw [hG v hv, Matrix.one_apply_ne hne]
    · rw [if_neg hc, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem onQubit_pauli_comm (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) (Q : V → Pauli)
    (hQ : Q q = Pauli.I) : onQubit q M * pauliOp Q = pauliOp Q * onQubit q M := by
  unfold onQubit pauliOp
  rw [tensorOp_mul, tensorOp_mul]
  congr 1
  funext v
  by_cases hv : v = q
  · subst hv; simp [hQ, pmat_I]
  · simp [Function.update_of_ne hv]

theorem pauli_comm_gate (g : Gate V) (hg : GateOK g) (Q : V → Pauli)
    (hQ : ∀ v ∈ g.support, Q v = Pauli.I) (x : Record) (y : V → Fin 2) :
    Gate.kraus x y g * pauliOp Q = pauliOp Q * Gate.kraus x y g := by
  cases g with
  | idle q => simp [Gate.kraus]
  | prep q => exact onQubit_pauli_comm q _ Q (hQ q (by simp [Gate.support]))
  | meas q l => exact onQubit_pauli_comm q _ Q (hQ q (by simp [Gate.support]))
  | u1 q U => exact onQubit_pauli_comm q _ Q (hQ q (by simp [Gate.support]))
  | u2 q₁ q₂ U =>
    have hq := hg.1
    show onPair q₁ q₂ U * pauliOp Q = pauliOp Q * onPair q₁ q₂ U
    rw [onPair_eq_TS, pauliOp_eq_TS hq, hQ q₁ (by simp [Gate.support]),
      hQ q₂ (by simp [Gate.support]), pmat_I, Matrix.one_kronecker_one, TS_mul hq, TS_mul hq,
      Matrix.one_mul, Matrix.mul_one]
    congr 1
    funext v
    simp
  | ctrl S U =>
    show U x * pauliOp Q = pauliOp Q * U x
    unfold pauliOp
    exact (tensorOp_supp_comm _ S (U x) (fun v hv => by rw [hQ v hv, pmat_I]) (hg x).2.1).symm

/-! ## Moving a Pauli supported in `Ω` forward through a layer -/

def SuppIn (Ω : Finset V) (Q : V → Pauli) : Prop := ∀ v, v ∉ Ω → Q v = Pauli.I

noncomputable def labIf (Ω : Finset V) (g : Gate V) (Q : V → Pauli) : V → Pauli :=
  if g.support ⊆ Ω then labB g Q else Q

def RGate (Ω : Finset V) (g : Gate V) : Prop :=
  GateOK g ∧ (g.support ⊆ Ω → BGate g) ∧ (g.support ⊆ Ω ∨ Disjoint g.support Ω)

theorem move_gate (Ω : Finset V) (g : Gate V) (hg : RGate Ω g) (Q : V → Pauli) (hQ : SuppIn Ω Q)
    (x : Record) (y : V → Fin 2) :
    (∃ c, UM c ∧ Gate.kraus x y g * pauliOp Q = c • (pauliOp (labIf Ω g Q) * Gate.kraus x y g)) ∧
      SuppIn Ω (labIf Ω g Q) := by
  obtain ⟨hok, hb, hsd⟩ := hg
  by_cases hs : g.support ⊆ Ω
  · have hbg := hb hs
    have hK := bkraus_mem g hok hbg x y
    have hK' : (Gate.kraus x y g)ᴴ * Gate.kraus x y g = 1 := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
    obtain ⟨hconj, h1, _, _⟩ := conjB_and_props g hok hbg Q
    obtain ⟨c, _, hc⟩ := hconj x y
    refine ⟨⟨c, UM_of_conj hK hc, ?_⟩, ?_⟩
    · rw [labIf, if_pos hs, ← Matrix.smul_mul, ← hc, Matrix.mul_assoc (Gate.kraus x y g * pauliOp Q),
        hK', Matrix.mul_one]
    · intro v hv
      rw [labIf, if_pos hs, h1 v (fun h => hv (hs h))]
      exact hQ v hv
  · have hd : Disjoint g.support Ω := hsd.resolve_left hs
    refine ⟨⟨1, UM_one, ?_⟩, ?_⟩
    · rw [labIf, if_neg hs, one_smul]
      exact pauli_comm_gate g hok Q (fun v hv => hQ v (Finset.disjoint_left.mp hd hv)) x y
    · rw [labIf, if_neg hs]; exact hQ

noncomputable def labOm (Ω : Finset V) (L : List (Gate V)) (Q : V → Pauli) : V → Pauli :=
  labL (L.filter fun g => decide (g.support ⊆ Ω)) Q

theorem labOm_cons (Ω : Finset V) (g : Gate V) (L : List (Gate V)) (Q : V → Pauli) :
    labOm Ω (g :: L) Q = labIf Ω g (labOm Ω L Q) := by
  unfold labOm labIf
  by_cases hs : g.support ⊆ Ω
  · rw [List.filter_cons_of_pos (by simpa using hs), if_pos hs]; rfl
  · rw [List.filter_cons_of_neg (by simpa using hs), if_neg hs]

theorem move_layer (Ω : Finset V) (L : List (Gate V)) (hL : ∀ g ∈ L, RGate Ω g) (Q : V → Pauli)
    (hQ : SuppIn Ω Q) (x : Record) (y : V → Fin 2) :
    (∃ c, UM c ∧ layerKraus L x y * pauliOp Q = c • (pauliOp (labOm Ω L Q) * layerKraus L x y)) ∧
      SuppIn Ω (labOm Ω L Q) := by
  induction L with
  | nil => exact ⟨⟨1, UM_one, by simp [layerKraus, labOm, labL]⟩, hQ⟩
  | cons g rest ih =>
    obtain ⟨⟨c₁, hc₁, h₁⟩, hs₁⟩ := ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨⟨c₂, hc₂, h₂⟩, hs₂⟩ := move_gate Ω g (hL g (List.mem_cons_self ..)) _ hs₁ x y
    rw [labOm_cons]
    refine ⟨⟨c₁ * c₂, hc₁.mul hc₂, ?_⟩, hs₂⟩
    unfold layerKraus at h₁ ⊢
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, h₁, Matrix.mul_smul, ← Matrix.mul_assoc,
      h₂, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-! ## Products of Pauli strings -/

noncomputable def prodP (l : List (V → Pauli)) : Op V := (l.map pauliOp).prod

theorem UM.inv {c : ℂ} (h : UM c) : UM c⁻¹ := by
  unfold UM at *
  rw [star_inv₀, ← mul_inv, h, inv_one]

theorem prodP_sum (l : List (V → Pauli)) : ∃ c, UM c ∧ prodP l = c • pauliOp l.sum := by
  induction l with
  | nil => exact ⟨1, UM_one, by simp [prodP, pauliOp_zero]⟩
  | cons A l ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * ∏ v, psign (A v) (l.sum v), hc.mul (psign_UM _ _), ?_⟩
    rw [prodP, List.map_cons, List.prod_cons, ← prodP, h, Matrix.mul_smul, pauliOp_mul, smul_smul,
      List.sum_cons]

theorem prodP_append (l₁ l₂ : List (V → Pauli)) : prodP (l₁ ++ l₂) = prodP l₁ * prodP l₂ := by
  simp [prodP, List.map_append, List.prod_append]

theorem prodP_eq_of_sum (l₁ l₂ : List (V → Pauli)) (h : l₁.sum = l₂.sum) :
    ∃ c, UM c ∧ prodP l₁ = c • prodP l₂ := by
  obtain ⟨c₁, hc₁, h₁⟩ := prodP_sum l₁
  obtain ⟨c₂, hc₂, h₂⟩ := prodP_sum l₂
  refine ⟨c₁ * c₂⁻¹, UM.mul hc₁ (UM.inv hc₂), ?_⟩
  rw [h₁, h₂, smul_smul, h, mul_assoc, inv_mul_cancel₀ (UM_ne_zero hc₂), mul_one]

theorem move_list (Ω : Finset V) (L : List (Gate V)) (hL : ∀ g ∈ L, RGate Ω g)
    (l : List (V → Pauli)) (hl : ∀ A ∈ l, SuppIn Ω A) (x : Record) (y : V → Fin 2) :
    ∃ c, UM c ∧ layerKraus L x y * prodP l = c • (prodP (l.map (labOm Ω L)) * layerKraus L x y) := by
  induction l with
  | nil => exact ⟨1, UM_one, by simp [prodP]⟩
  | cons A l ih =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih (fun A' hA' => hl A' (List.mem_cons_of_mem _ hA'))
    obtain ⟨⟨c₂, hc₂, h₂⟩, _⟩ := move_layer Ω L hL A (hl A (List.mem_cons_self ..)) x y
    refine ⟨c₂ * c₁, hc₂.mul hc₁, ?_⟩
    rw [prodP, List.map_cons, List.prod_cons, ← prodP, ← Matrix.mul_assoc, h₂, Matrix.smul_mul,
      Matrix.mul_assoc, h₁, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [prodP, List.map_cons, List.prod_cons, Matrix.mul_assoc]

/-! ## Cleaning one rectangle -/

def restr (Ω : Finset V) (P : V → Pauli) : V → Pauli := fun v => if v ∈ Ω then P v else Pauli.I

def restrC (Ω : Finset V) (P : V → Pauli) : V → Pauli := fun v => if v ∈ Ω then Pauli.I else P v

theorem restr_add (Ω : Finset V) (P : V → Pauli) : restr Ω P + restrC Ω P = P := by
  funext v
  simp only [Pi.add_apply, restr, restrC]
  split_ifs
  · rw [show Pauli.I = (0 : Pauli) from rfl, add_zero]
  · rw [show Pauli.I = (0 : Pauli) from rfl, zero_add]

theorem restr_supp (Ω : Finset V) (P : V → Pauli) : SuppIn Ω (restr Ω P) := by
  intro v hv; simp [restr, hv]

/-- propagation of a Pauli sitting after layer `s` through the layers `s+1, …, s+k`,
restricted to the gates inside `Ω` -/
noncomputable def iterOm (C : Circuit V) (Ω : Finset V) (s : ℕ) : ℕ → (V → Pauli) → (V → Pauli)
  | 0, P => P
  | k + 1, P => labOm Ω (C.layerAt (s + 1 + k)) (iterOm C Ω s k P)

noncomputable def Kp (C : Circuit V) (f : ℕ → V → Pauli) (x : Record) (y : ℕ → V → Fin 2) (n : ℕ) :
    Op V :=
  ((List.range n).map fun s => pauliOp (f s) * layerKraus (C.layerAt s) x (y s)).reverse.prod

theorem Kp_succ (C : Circuit V) (f : ℕ → V → Pauli) (x : Record) (y : ℕ → V → Fin 2) (n : ℕ) :
    Kp C f x y (n + 1) = (pauliOp (f n) * layerKraus (C.layerAt n) x (y n)) * Kp C f x y n := by
  simp [Kp, List.range_succ, List.map_append, List.reverse_append]

theorem noisyKraus_Kp (C : Circuit V) (F : Fault C.depth V) (x : Record) (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F x y = Kp C (InflK.extF F) x (InflK.extY y) C.depth := by
  rw [InflK.noisyKraus_eq]; rfl

/-- the pending pieces after the fault of layer `n - 1` -/
noncomputable def pieces (C : Circuit V) (Ω : Finset V) (t Δ : ℕ) (f : ℕ → V → Pauli) (n : ℕ) :
    List (V → Pauli) :=
  if t ≤ n ∧ n ≤ t + Δ - 1 then
    (List.range (n - t)).map fun i => iterOm C Ω (t + i) (n - 1 - (t + i)) (restr Ω (f (t + i)))
  else []

/-- the cleaned fault -/
noncomputable def clf (C : Circuit V) (Ω : Finset V) (t Δ : ℕ) (f : ℕ → V → Pauli) (s : ℕ) :
    V → Pauli :=
  if t ≤ s ∧ s + 1 ≤ t + Δ - 1 then restrC Ω (f s)
  else if s = t + Δ - 1 then
    f s + ((List.range (Δ - 1)).map fun i =>
      iterOm C Ω (t + i) (t + Δ - 1 - (t + i)) (restr Ω (f (t + i)))).sum
  else f s

theorem iter_supp (C : Circuit V) (Ω : Finset V) (s k : ℕ)
    (hlay : ∀ k' < k, ∀ g ∈ C.layerAt (s + 1 + k'), RGate Ω g) (P : V → Pauli) (hP : SuppIn Ω P) :
    SuppIn Ω (iterOm C Ω s k P) := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    exact (move_layer Ω _ (hlay k (by omega)) _ (ih (fun k' hk' => hlay k' (by omega))) z0 y0).2

theorem iterOm_succ (C : Circuit V) (Ω : Finset V) (s k : ℕ) (P : V → Pauli) :
    iterOm C Ω s (k + 1) P = labOm Ω (C.layerAt (s + 1 + k)) (iterOm C Ω s k P) := rfl

theorem kraus_clean (C : Circuit V) (Ω : Finset V) (t Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hR : ∀ s, t ≤ s → s < t + Δ → ∀ g ∈ C.layerAt s, RGate Ω g)
    (f : ℕ → V → Pauli) (x : Record) (y : ℕ → V → Fin 2) (n : ℕ) :
    ∃ c, UM c ∧ Kp C f x y n = c • (prodP (pieces C Ω t Δ f n) * Kp C (clf C Ω t Δ f) x y n) := by
  induction n with
  | zero =>
    refine ⟨1, UM_one, ?_⟩
    have : pieces C Ω t Δ f 0 = [] := by
      unfold pieces; split_ifs <;> simp
    rw [this]; simp [Kp, prodP]
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    rw [Kp_succ, Kp_succ, h, Matrix.mul_smul]
    set g := clf C Ω t Δ f with hg
    have hsuppP : ∀ m, t ≤ m → m ≤ t + Δ - 1 → ∀ A ∈ pieces C Ω t Δ f m, SuppIn Ω A := by
      intro m hm1 hm2 A hA
      unfold pieces at hA
      rw [if_pos ⟨hm1, hm2⟩, List.mem_map] at hA
      obtain ⟨i, hi, rfl⟩ := hA
      rw [List.mem_range] at hi
      apply iter_supp C Ω (t + i) _ (fun k' hk' => hR _ (by omega) (by omega)) _ (restr_supp _ _)
    by_cases hA : n < t ∨ t + Δ - 1 < n
    · -- outside the rectangle
      have hp1 : pieces C Ω t Δ f n = [] := by
        unfold pieces; split_ifs with hh
        · have : n - t = 0 := by omega
          rw [this]; rfl
        · rfl
      have hp2 : pieces C Ω t Δ f (n + 1) = [] := by
        unfold pieces; split_ifs with hh
        · have : n + 1 - t = 0 := by omega
          rw [this]; rfl
        · rfl
      have hgn : g n = f n := by
        rw [hg]; unfold clf; rw [if_neg (by omega), if_neg (by omega)]
      refine ⟨c, hc, ?_⟩
      rw [hp1, hp2, hgn]
      simp [prodP, Matrix.mul_assoc]
    push Not at hA
    obtain ⟨hA1, hA2⟩ := hA
    have hRn : ∀ g' ∈ C.layerAt n, RGate Ω g' := hR n hA1 (by omega)
    obtain ⟨c', hc', h'⟩ := move_list Ω _ hRn (pieces C Ω t Δ f n) (hsuppP n hA1 hA2) x (y n)
    have hpn : pieces C Ω t Δ f n = (List.range (n - t)).map fun i =>
        iterOm C Ω (t + i) (n - 1 - (t + i)) (restr Ω (f (t + i))) := by
      unfold pieces; rw [if_pos ⟨hA1, hA2⟩]
    have hmap : (pieces C Ω t Δ f n).map (labOm Ω (C.layerAt n)) = (List.range (n - t)).map fun i =>
        iterOm C Ω (t + i) (n - (t + i)) (restr Ω (f (t + i))) := by
      rw [hpn, List.map_map]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp]
      rw [show n - (t + i) = (n - 1 - (t + i)) + 1 by omega, iterOm_succ,
        show t + i + 1 + (n - 1 - (t + i)) = n by omega]
    by_cases hB : n = t + Δ - 1
    · -- the right boundary
      have hp2 : pieces C Ω t Δ f (n + 1) = [] := by
        unfold pieces; rw [if_neg (by omega)]
      have hgn : g n = f n + ((List.range (Δ - 1)).map fun i =>
          iterOm C Ω (t + i) (t + Δ - 1 - (t + i)) (restr Ω (f (t + i)))).sum := by
        rw [hg]; unfold clf; rw [if_neg (by omega), if_pos hB]
      have hnt : n - t = Δ - 1 := by omega
      rw [hnt] at hmap
      rw [← hB] at hgn
      obtain ⟨c'', hc'', h''⟩ := prodP_eq_of_sum (f n :: (pieces C Ω t Δ f n).map
        (labOm Ω (C.layerAt n))) [g n] (by rw [hgn, hmap]; simp)
      refine ⟨c * c' * c'', (hc.mul hc').mul hc'', ?_⟩
      rw [hp2]
      calc c • (pauliOp (f n) * (layerKraus (C.layerAt n) x (y n)) * (prodP (pieces C Ω t Δ f n) * Kp C g x y n))
          = c • (pauliOp (f n) * (layerKraus (C.layerAt n) x (y n) * prodP (pieces C Ω t Δ f n)) * Kp C g x y n) := by
            simp only [Matrix.mul_assoc]
        _ = (c * c') • (prodP (f n :: (pieces C Ω t Δ f n).map (labOm Ω (C.layerAt n))) * (layerKraus (C.layerAt n) x (y n)) *
            Kp C g x y n) := by
            rw [h']
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, prodP,
              List.map_cons, List.prod_cons]
        _ = _ := by
            rw [h'']
            simp only [Matrix.smul_mul, smul_smul, prodP, List.map_cons, List.prod_cons,
              List.map_nil, List.prod_nil, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    · -- interior
      have hB' : n + 1 ≤ t + Δ - 1 := by omega
      have hp2 : pieces C Ω t Δ f (n + 1) =
          (pieces C Ω t Δ f n).map (labOm Ω (C.layerAt n)) ++ [restr Ω (f n)] := by
        rw [hmap]
        unfold pieces
        rw [if_pos ⟨by omega, hB'⟩, show n + 1 - t = (n - t) + 1 by omega, List.range_succ,
          List.map_append]
        have e1 : (List.range (n - t)).map (fun i =>
            iterOm C Ω (t + i) (n + 1 - 1 - (t + i)) (restr Ω (f (t + i)))) =
            (List.range (n - t)).map (fun i =>
            iterOm C Ω (t + i) (n - (t + i)) (restr Ω (f (t + i)))) := by
          apply List.map_congr_left
          intro i hi
          rw [show n + 1 - 1 - (t + i) = n - (t + i) by omega]
        rw [e1]
        have e2 : t + (n - t) = n := by omega
        simp only [List.map_cons, List.map_nil, e2, show n + 1 - 1 - n = 0 by omega]
        rfl
      have hgn : g n = restrC Ω (f n) := by
        rw [hg]; unfold clf; rw [if_pos ⟨hA1, hB'⟩]
      obtain ⟨c'', hc'', h''⟩ := prodP_eq_of_sum (f n :: (pieces C Ω t Δ f n).map
        (labOm Ω (C.layerAt n))) ((pieces C Ω t Δ f n).map (labOm Ω (C.layerAt n)) ++
          [restr Ω (f n), restrC Ω (f n)]) (by
            rw [List.sum_cons, List.sum_append, List.sum_cons, List.sum_cons, List.sum_nil,
              add_zero, restr_add, add_comm])
      refine ⟨c * c' * c'', (hc.mul hc').mul hc'', ?_⟩
      rw [hp2, hgn]
      calc c • (pauliOp (f n) * (layerKraus (C.layerAt n) x (y n)) * (prodP (pieces C Ω t Δ f n) * Kp C g x y n))
          = c • (pauliOp (f n) * (layerKraus (C.layerAt n) x (y n) * prodP (pieces C Ω t Δ f n)) * Kp C g x y n) := by
            simp only [Matrix.mul_assoc]
        _ = (c * c') • (prodP (f n :: (pieces C Ω t Δ f n).map (labOm Ω (C.layerAt n))) * (layerKraus (C.layerAt n) x (y n)) *
            Kp C g x y n) := by
            rw [h']
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, prodP,
              List.map_cons, List.prod_cons]
        _ = _ := by
            rw [h'']
            simp only [Matrix.smul_mul, smul_smul]
            congr 1
            rw [show (pieces C Ω t Δ f n).map (labOm Ω (C.layerAt n)) ++
                [restr Ω (f n), restrC Ω (f n)] =
                ((pieces C Ω t Δ f n).map (labOm Ω (C.layerAt n)) ++ [restr Ω (f n)]) ++
                [restrC Ω (f n)] by simp, prodP_append]
            simp [prodP, Matrix.mul_assoc]

theorem Kp_congr (C : Circuit V) (f f' : ℕ → V → Pauli) (x : Record) (y : ℕ → V → Fin 2) (n : ℕ)
    (h : ∀ s < n, f s = f' s) : Kp C f x y n = Kp C f' x y n := by
  unfold Kp
  congr 2
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [h s hs]

def toFault {D : ℕ} (g : ℕ → V → Pauli) : Fault D V := fun s => g s.val

theorem pieces_end (C : Circuit V) (Ω : Finset V) (t Δ : ℕ) (f : ℕ → V → Pauli) (n : ℕ)
    (hn : t + Δ ≤ n) (hΔ : 1 ≤ Δ) : pieces C Ω t Δ f n = [] := by
  unfold pieces; rw [if_neg (by omega)]

/-- cleaning one rectangle does not change the noisy channel -/
theorem channel_clean (C : Circuit V) (Ω : Finset V) (t Δ : ℕ) (hΔ : 1 ≤ Δ) (htD : t + Δ ≤ C.depth)
    (hR : ∀ s, t ≤ s → s < t + Δ → ∀ g ∈ C.layerAt s, RGate Ω g) (F : Fault C.depth V) :
    C.noisyChannel F = C.noisyChannel (toFault (clf C Ω t Δ (InflK.extF F))) := by
  funext ρ
  unfold Circuit.noisyChannel Circuit.noisyBranch
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [noisyKraus_Kp, noisyKraus_Kp]
    obtain ⟨c, hc, h⟩ := kraus_clean C Ω t Δ hΔ hR (InflK.extF F) (C.extLabels x) (InflK.extY y)
      C.depth
    have hK : Kp C (clf C Ω t Δ (InflK.extF F)) (C.extLabels x) (InflK.extY y) C.depth =
        Kp C (InflK.extF (toFault (clf C Ω t Δ (InflK.extF F)) : Fault C.depth V)) (C.extLabels x)
          (InflK.extY y) C.depth := by
      apply Kp_congr
      intro s hs
      simp only [InflK.extF, dif_pos hs, toFault]
    rw [h, pieces_end C Ω t Δ _ C.depth htD hΔ, ← hK]
    have e1 : prodP ([] : List (V → Pauli)) = 1 := rfl
    rw [e1, Matrix.one_mul, conj_UM hc]
  · rfl

/-! ## Cleaning all rectangles -/

section multi

variable (C : Circuit V) {m : ℕ} (R : Fin m → Rect V)

def bnd (j : Fin m) : ℕ := (R j).t + (R j).Δ - 1

noncomputable def Qj (f : ℕ → V → Pauli) (j : Fin m) : V → Pauli :=
  ((List.range ((R j).Δ - 1)).map fun i =>
    iterOm C (R j).Ω ((R j).t + i) ((R j).t + (R j).Δ - 1 - ((R j).t + i))
      (restr (R j).Ω (f ((R j).t + i)))).sum

open Classical in
noncomputable def cutF (f : ℕ → V → Pauli) (k : ℕ) : ℕ → V → Pauli := fun s v =>
  (if ∃ j : Fin m, j.val < k ∧ (R j).InInterior s v then Pauli.I else f s v) +
    ∑ j : Fin m, (if j.val < k ∧ s = bnd R j then Qj C R f j v else Pauli.I)

theorem suppIn_sum (Ω : Finset V) (l : List (V → Pauli)) (hl : ∀ A ∈ l, SuppIn Ω A) :
    SuppIn Ω l.sum := by
  induction l with
  | nil => intro v _; rfl
  | cons A l ih =>
    intro v hv
    rw [List.sum_cons, Pi.add_apply, hl A (List.mem_cons_self ..) v hv,
      ih (fun A' hA' => hl A' (List.mem_cons_of_mem _ hA')) v hv]
    rfl

variable {C R}

theorem Qj_supp (hRg : ∀ j : Fin m, ∀ s, (R j).t ≤ s → s < (R j).t + (R j).Δ →
      ∀ g ∈ C.layerAt s, RGate (R j).Ω g)
    (f : ℕ → V → Pauli) (j : Fin m) : SuppIn (R j).Ω (Qj C R f j) := by
  apply suppIn_sum
  intro A hA
  rw [List.mem_map] at hA
  obtain ⟨i, hi, rfl⟩ := hA
  rw [List.mem_range] at hi
  exact iter_supp C _ _ _ (fun k' hk' => hRg j _ (by omega) (by omega)) _ (restr_supp _ _)

theorem Qj_congr (f f' : ℕ → V → Pauli) (j : Fin m)
    (h : ∀ i < (R j).Δ - 1, restr (R j).Ω (f ((R j).t + i)) = restr (R j).Ω (f' ((R j).t + i))) :
    Qj C R f j = Qj C R f' j := by
  unfold Qj
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [h i hi]

theorem pauliI_zero : (Pauli.I : Pauli) = 0 := rfl

theorem sum_split_k {k : ℕ} (hk : k < m) (s : ℕ) (v : V) (f : ℕ → V → Pauli) :
    ∑ j : Fin m, (if j.val < k + 1 ∧ s = bnd R j then Qj C R f j v else Pauli.I) =
      ∑ j : Fin m, (if j.val < k ∧ s = bnd R j then Qj C R f j v else Pauli.I) +
        (if s = bnd R ⟨k, hk⟩ then Qj C R f ⟨k, hk⟩ v else Pauli.I) := by
  have e : ∀ j : Fin m, (if j.val < k + 1 ∧ s = bnd R j then Qj C R f j v else Pauli.I) =
      (if j.val < k ∧ s = bnd R j then Qj C R f j v else Pauli.I) +
        (if j = ⟨k, hk⟩ then (if s = bnd R j then Qj C R f j v else Pauli.I) else Pauli.I) := by
    intro j
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      have h1 : ¬ (k < k ∧ s = bnd R ⟨k, hk⟩) := fun h => Nat.lt_irrefl k h.1
      have h2 : (k < k + 1 ∧ s = bnd R ⟨k, hk⟩) ↔ s = bnd R ⟨k, hk⟩ := by simp
      simp only [h2, if_neg h1, if_true, pauliI_zero, zero_add]
    · have hjk : j.val ≠ k := fun h => hj (Fin.ext h)
      have hiff : j.val < k + 1 ↔ j.val < k := by omega
      simp only [hiff, if_neg hj, pauliI_zero, add_zero]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj; rw [if_neg hj]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mem_of_int {Rj : Rect V} {s : ℕ} {v : V} (h : Rj.InInterior s v) : Rj.Mem s v := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by omega, h3⟩

theorem mem_of_bnd {Rj : Rect V} (hΔ : 1 ≤ Rj.Δ) {v : V} (hv : v ∈ Rj.Ω) :
    Rj.Mem (Rj.t + Rj.Δ - 1) v := ⟨by omega, by omega, hv⟩

theorem eq_of_mem (hdisj : PairwiseDisjointRects R) {i j : Fin m} {s : ℕ} {v : V}
    (hi : (R i).Mem s v) (hj : (R j).Mem s v) : i = j := by
  by_contra hne; exact hdisj i j hne s v ⟨hi, hj⟩

theorem sum_I {ι : Type*} (S : Finset ι) (g : ι → Pauli) (h : ∀ i ∈ S, g i = Pauli.I) :
    ∑ i ∈ S, g i = Pauli.I := by
  rw [Finset.sum_eq_zero h]; rfl

open Classical in
theorem cut_step (hdisj : PairwiseDisjointRects R) (hΔ : ∀ j, 1 ≤ (R j).Δ)
    (hRg : ∀ j : Fin m, ∀ s, (R j).t ≤ s → s < (R j).t + (R j).Δ →
      ∀ g ∈ C.layerAt s, RGate (R j).Ω g)
    (f : ℕ → V → Pauli) (k : ℕ) (hk : k < m) :
    clf C (R ⟨k, hk⟩).Ω (R ⟨k, hk⟩).t (R ⟨k, hk⟩).Δ (cutF C R f k) = cutF C R f (k + 1) := by
  set kk : Fin m := ⟨k, hk⟩ with hkk
  have hQoff : ∀ (g : ℕ → V → Pauli) (j : Fin m) (u : V), Qj C R g j u ≠ Pauli.I → u ∈ (R j).Ω :=
    fun g j u h => by
      by_contra hu; exact h (Qj_supp hRg g j u hu)
  -- the boundary pieces of other rectangles vanish on the wires of `R kk`
  have hother : ∀ (g : ℕ → V → Pauli) (j : Fin m) (s : ℕ) (u : V), (R kk).Mem s u → j ≠ kk →
      s = bnd R j → Qj C R g j u = Pauli.I := by
    intro g j s u hm hj hs
    by_contra hne
    have hu := hQoff g j u hne
    have := mem_of_bnd (hΔ j) hu
    rw [← show bnd R j = (R j).t + (R j).Δ - 1 from rfl, ← hs] at this
    exact hj (eq_of_mem hdisj this hm)
  have hint_other : ∀ (j : Fin m) (s : ℕ) (u : V), (R kk).Mem s u → j ≠ kk →
      ¬ (R j).InInterior s u := by
    intro j s u hm hj hi
    exact hj (eq_of_mem hdisj (mem_of_int hi) hm)
  funext s v
  unfold clf
  split_ifs with h1 h2
  · -- interior layer of `R kk`
    simp only [restrC]
    split_ifs with hv
    · -- inside `Ω`
      have hint : (R kk).InInterior s v := ⟨by omega, by omega, hv⟩
      unfold cutF
      rw [if_pos ⟨kk, by simp [hkk], hint⟩]
      rw [sum_I]
      · rfl
      · intro j _
        split_ifs with hj
        · by_cases hjk : j = kk
          · rw [hjk] at hj; exact absurd hj.2 (by unfold bnd; omega)
          · exact hother f j s v (mem_of_int hint) hjk hj.2
        · rfl
    · -- outside `Ω`
      unfold cutF
      rw [sum_split_k hk s v f, ← hkk, if_neg (show ¬ s = bnd R kk by unfold bnd; omega)]
      have hiff : (∃ j : Fin m, j.val < k + 1 ∧ (R j).InInterior s v) ↔
          (∃ j : Fin m, j.val < k ∧ (R j).InInterior s v) := by
        constructor
        · rintro ⟨j, hj1, hj2⟩
          refine ⟨j, ?_, hj2⟩
          by_contra hjk
          have : j = kk := Fin.ext (by simp [hkk]; omega)
          rw [this] at hj2
          exact hv hj2.2.2
        · rintro ⟨j, hj1, hj2⟩; exact ⟨j, by omega, hj2⟩
      simp only [hiff, pauliI_zero, add_zero]
  · -- the right boundary of `R kk`
    have hQ : Qj C R (cutF C R f k) kk = Qj C R f kk := by
      apply Qj_congr
      intro i hi
      funext u
      simp only [restr]
      split_ifs with hu
      · have hint : (R kk).InInterior ((R kk).t + i) u := ⟨by omega, by omega, hu⟩
        unfold cutF
        rw [if_neg]
        · rw [sum_I, pauliI_zero, add_zero]
          intro j _
          split_ifs with hj
          · have hjk : j ≠ kk := fun h => by rw [h] at hj; simp [hkk] at hj
            exact hother f j _ u (mem_of_int hint) hjk hj.2
          · rfl
        · rintro ⟨j, hj1, hj2⟩
          have hjk : j ≠ kk := fun h => by rw [h] at hj1; simp [hkk] at hj1
          exact hint_other j _ u (mem_of_int hint) hjk hj2
      · rfl
    show (cutF C R f k s + Qj C R (cutF C R f k) kk) v = cutF C R f (k + 1) s v
    rw [hQ, Pi.add_apply]
    unfold cutF
    rw [sum_split_k hk s v f, ← hkk, if_pos (show s = bnd R kk from h2)]
    have hiff : (∃ j : Fin m, j.val < k + 1 ∧ (R j).InInterior s v) ↔
        (∃ j : Fin m, j.val < k ∧ (R j).InInterior s v) := by
      constructor
      · rintro ⟨j, hj1, hj2⟩
        refine ⟨j, ?_, hj2⟩
        by_contra hjk
        have : j = kk := Fin.ext (by simp [hkk]; omega)
        rw [this] at hj2
        have := hj2.2.1
        omega
      · rintro ⟨j, hj1, hj2⟩; exact ⟨j, by omega, hj2⟩
    simp only [hiff, add_assoc]
  · -- elsewhere
    unfold cutF
    rw [sum_split_k hk s v f, ← hkk, if_neg (show ¬ s = bnd R kk from h2)]
    have hiff : (∃ j : Fin m, j.val < k + 1 ∧ (R j).InInterior s v) ↔
        (∃ j : Fin m, j.val < k ∧ (R j).InInterior s v) := by
      constructor
      · rintro ⟨j, hj1, hj2⟩
        refine ⟨j, ?_, hj2⟩
        by_contra hjk
        have : j = kk := Fin.ext (by simp [hkk]; omega)
        rw [this] at hj2
        obtain ⟨a, b, _⟩ := hj2
        exact h1 ⟨by omega, by omega⟩
      · rintro ⟨j, hj1, hj2⟩; exact ⟨j, by omega, hj2⟩
    simp only [hiff, pauliI_zero, add_zero]

theorem bgate_of_unitary (g : Gate V) (h : g.IsUnitaryGate) : BGate g := by
  cases g with
  | idle q => exact Or.inr ⟨q, rfl⟩
  | prep q => simp [Gate.IsUnitaryGate] at h
  | meas q l => simp [Gate.IsUnitaryGate] at h
  | u1 q U => exact Or.inl rfl
  | u2 q₁ q₂ U => exact Or.inl rfl
  | ctrl S U => exact Or.inl rfl

theorem rgate_of (hC : C.IsCliffordCircuit) (Rj : Rect V) (hRj : Rj.IsUnitaryFor C) (s : ℕ)
    (hs1 : Rj.t ≤ s) (hs2 : s < Rj.t + Rj.Δ) (g : Gate V) (hg : g ∈ C.layerAt s) : RGate Rj.Ω g := by
  obtain ⟨⟨hΔ, htD, hsd⟩, hu⟩ := hRj
  refine ⟨(layerOK_of C hC s (by omega)).2.2 g hg, fun hsub => bgate_of_unitary g (hu s hs1 hs2 g hg hsub),
    hsd s hs1 hs2 g hg⟩

theorem cutF_out (hval : ∀ j, (R j).IsValidFor C) (f : ℕ → V → Pauli) (hf : ∀ s, C.depth ≤ s → f s = 0)
    (k s : ℕ) (hs : C.depth ≤ s) : cutF C R f k s = 0 := by
  funext v
  unfold cutF
  rw [if_neg, sum_I]
  · rw [hf s hs]; rfl
  · intro j _
    rw [if_neg]
    rintro ⟨_, hj⟩
    have := (hval j).2.1
    have := (hval j).1
    unfold bnd at hj
    omega
  · rintro ⟨j, _, hj⟩
    have := (hval j).2.1
    obtain ⟨_, h2, _⟩ := hj
    omega

theorem cutF_zero (f : ℕ → V → Pauli) : cutF C R f 0 = f := by
  funext s v
  unfold cutF
  rw [if_neg (by rintro ⟨j, hj, _⟩; omega), sum_I]
  · rw [pauliI_zero, add_zero]
  · intro j _; rw [if_neg (by omega)]

theorem channel_cut (hC : C.IsCliffordCircuit) (hdisj : PairwiseDisjointRects R)
    (hR : ∀ j, (R j).IsUnitaryFor C) (F : Fault C.depth V) (k : ℕ) (hk : k ≤ m) :
    C.noisyChannel F = C.noisyChannel (toFault (cutF C R (InflK.extF F) k)) := by
  have hval : ∀ j, (R j).IsValidFor C := fun j => (hR j).1
  have hΔ : ∀ j, 1 ≤ (R j).Δ := fun j => (hval j).1
  have hRg : ∀ j : Fin m, ∀ s, (R j).t ≤ s → s < (R j).t + (R j).Δ →
      ∀ g ∈ C.layerAt s, RGate (R j).Ω g := fun j s h1 h2 g hg => rgate_of hC (R j) (hR j) s h1 h2 g hg
  have hext0 : ∀ s, C.depth ≤ s → InflK.extF F s = 0 := by
    intro s hs; funext v; simp [InflK.extF, show ¬ s < C.depth by omega]; rfl
  induction k with
  | zero =>
    rw [cutF_zero]
    congr 1
    funext s v
    simp [toFault, InflK.extF]
  | succ k ih =>
    rw [ih (by omega)]
    have hkm : k < m := by omega
    rw [channel_clean C (R ⟨k, hkm⟩).Ω (R ⟨k, hkm⟩).t (R ⟨k, hkm⟩).Δ (hΔ _) (hval _).2.1 (hRg _)]
    have e : InflK.extF (toFault (cutF C R (InflK.extF F) k) : Fault C.depth V) =
        cutF C R (InflK.extF F) k := by
      funext s
      by_cases hs : s < C.depth
      · simp only [InflK.extF, dif_pos hs, toFault]
      · simp only [InflK.extF, dif_neg hs]
        rw [cutF_out hval _ hext0 k s (by omega)]; rfl
    rw [e, cut_step hdisj hΔ hRg]

theorem cutF_int (hdisj : PairwiseDisjointRects R) (hΔ : ∀ j, 1 ≤ (R j).Δ)
    (hRg : ∀ j : Fin m, ∀ s, (R j).t ≤ s → s < (R j).t + (R j).Δ →
      ∀ g ∈ C.layerAt s, RGate (R j).Ω g)
    (f : ℕ → V → Pauli) (j : Fin m) (s : ℕ) (v : V) (hint : (R j).InInterior s v) :
    cutF C R f m s v = Pauli.I := by
  unfold cutF
  rw [if_pos ⟨j, j.isLt, hint⟩, sum_I]
  · rfl
  · intro j' _
    split_ifs with hj
    · by_contra hne
      have hu : v ∈ (R j').Ω := by
        by_contra hu; exact hne (Qj_supp hRg f j' v hu)
      have hm := mem_of_bnd (hΔ j') hu
      rw [show (R j').t + (R j').Δ - 1 = bnd R j' from rfl, ← hj.2] at hm
      have := eq_of_mem hdisj hm (mem_of_int hint)
      subst this
      obtain ⟨_, h2, _⟩ := hint
      have := hj.2
      unfold bnd at this
      omega
    · rfl

theorem ls_cells2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {D D' : ℕ}
    (F' : Ω → Fault D' V) (p : ℝ) (hp0 : 0 ≤ p) (hF : IsLocalStochastic μ F' p)
    (pos : Fin D → Fin D') (lab : Fin D → (V → Pauli) → (V → Pauli))
    (hpos : ∀ t t', pos t = pos t' → (∃ P v, lab t P v ≠ Pauli.I) → (∃ P v, lab t' P v ≠ Pauli.I) → t = t')
    (cell : Fin D → V → Finset V)
    (hc1 : ∀ t v, v ∈ cell t v) (hc2 : ∀ t v, (cell t v).card ≤ 2)
    (hc3 : ∀ t v u, u ∈ cell t v → cell t u = cell t v)
    (hlc : ∀ t P v, lab t P v ≠ Pauli.I → ∃ u ∈ cell t v, P u ≠ Pauli.I) :
    IsLocalStochastic μ (fun ω t => lab t (F' ω (pos t))) (Real.sqrt (2 * p)) := by
  refine ⟨(measurable_of_countable (fun (G : Fault D' V) (t : Fin D) => lab t (G (pos t)))).comp
    hF.1, fun W => ?_⟩
  show μ {ω | W ⊆ Fault.supp (fun t => lab t (F' ω (pos t)))} ≤ _
  by_cases hq2 : 1 < 2 * p
  · calc μ _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * p) ^ W.card) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply one_le_pow₀
          rw [Real.one_le_sqrt]; exact hq2.le
  push Not at hq2
  by_cases hact : ∀ w ∈ W, ∃ P u, lab w.1 P u ≠ Pauli.I
  swap
  · push Not at hact
    obtain ⟨w, hw, hw'⟩ := hact
    have : {ω | W ⊆ Fault.supp (fun t => lab t (F' ω (pos t)))} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      have := hsub hw
      simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this (hw' _ _)
    rw [this, measure_empty]; exact bot_le
  set GS : Finset (Fin D × Finset V) := W.image (fun w => (w.1, cell w.1 w.2)) with hGS
  have hGSmem : ∀ tc ∈ GS, ∃ w ∈ W, tc = (w.1, cell w.1 w.2) := by
    intro tc htc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp htc
    exact ⟨w, hw, rfl⟩
  set Cs := GS.pi (fun tc => tc.2) with hCs
  let T : ((tc : Fin D × Finset V) → tc ∈ GS → V) → Finset (Fin D' × V) := fun c =>
    GS.attach.image (fun x => (pos x.1.1, c x.1 x.2))
  have hTcard : ∀ c ∈ Cs, GS.card ≤ (T c).card := by
    intro c hc
    rw [← Finset.card_attach (s := GS)]
    apply le_of_eq
    symm
    apply Finset.card_image_of_injective
    intro x1 x2 h12
    simp only [Prod.mk.injEq] at h12
    have hm1 : c x1.1 x1.2 ∈ x1.1.2 := Finset.mem_pi.mp hc x1.1 x1.2
    have hm2 : c x2.1 x2.2 ∈ x2.1.2 := Finset.mem_pi.mp hc x2.1 x2.2
    obtain ⟨w1, hw1W, hw1⟩ := hGSmem x1.1 x1.2
    obtain ⟨w2, hw2W, hw2⟩ := hGSmem x2.1 x2.2
    have ht : x1.1.1 = x2.1.1 := by
      apply hpos _ _ h12.1
      · rw [hw1]; exact hact w1 hw1W
      · rw [hw2]; exact hact w2 hw2W
    have e1 : x1.1.2 = cell x1.1.1 w1.2 := by rw [hw1]
    have e2 : x2.1.2 = cell x2.1.1 w2.2 := by rw [hw2]
    have hu1 : c x1.1 x1.2 ∈ cell x1.1.1 w1.2 := e1 ▸ hm1
    have hu2 : c x1.1 x1.2 ∈ cell x2.1.1 w2.2 := by rw [h12.2]; exact e2 ▸ hm2
    apply Subtype.ext
    apply Prod.ext ht
    rw [e1, e2, ← hc3 _ _ _ hu1, ← hc3 _ _ _ hu2, ht]
  have hEsub : {ω | W ⊆ Fault.supp (fun t => lab t (F' ω (pos t)))} ⊆
      ⋃ c ∈ Cs, {ω | T c ⊆ (F' ω).supp} := by
    intro ω hω
    have hch : ∀ tc (htc : tc ∈ GS), ∃ u ∈ tc.2, F' ω (pos tc.1) u ≠ Pauli.I := by
      intro tc htc
      obtain ⟨w, hw, rfl⟩ := hGSmem tc htc
      have := hω hw
      simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hlc w.1 _ w.2 this
    choose c hc1' hc2' using hch
    rw [Set.mem_iUnion₂]
    refine ⟨c, Finset.mem_pi.mpr hc1', ?_⟩
    intro u hu
    simp only [T, Finset.mem_image, Finset.mem_attach, true_and] at hu
    obtain ⟨x, rfl⟩ := hu
    simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc2' x.1 x.2
  have hterm : ∀ c ∈ Cs, μ {ω | T c ⊆ (F' ω).supp} ≤ ENNReal.ofReal (p ^ GS.card) := by
    intro c hc
    calc μ {ω | T c ⊆ (F' ω).supp} ≤ ENNReal.ofReal (p ^ (T c).card) := hF.2 (T c)
      _ ≤ ENNReal.ofReal (p ^ GS.card) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hp0 (by linarith) (hTcard c hc))
  have hCscard : (Cs.card : ℝ) ≤ (2 : ℝ) ^ GS.card := by
    rw [hCs, Finset.card_pi]
    push_cast
    calc (∏ tc ∈ GS, ((tc.2.card : ℕ) : ℝ)) ≤ ∏ _tc ∈ GS, (2 : ℝ) := by
          apply Finset.prod_le_prod (fun tc _ => by positivity)
          intro tc htc
          obtain ⟨w, _, rfl⟩ := hGSmem tc htc
          exact_mod_cast hc2 w.1 w.2
      _ = (2 : ℝ) ^ GS.card := by rw [Finset.prod_const]
  have hWcard : W.card ≤ 2 * GS.card := by
    have hsub : W ⊆ GS.biUnion (fun tc => tc.2.image (fun u => (tc.1, u))) := by
      intro w hw
      rw [Finset.mem_biUnion]
      refine ⟨(w.1, cell w.1 w.2), Finset.mem_image_of_mem _ hw, ?_⟩
      rw [Finset.mem_image]
      exact ⟨w.2, hc1 w.1 w.2, rfl⟩
    calc W.card ≤ (GS.biUnion (fun tc => tc.2.image (fun u => (tc.1, u)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ tc ∈ GS, (tc.2.image (fun u => (tc.1, u))).card := Finset.card_biUnion_le
      _ ≤ ∑ _tc ∈ GS, 2 := by
          apply Finset.sum_le_sum
          intro tc htc
          obtain ⟨w, _, rfl⟩ := hGSmem tc htc
          exact le_trans Finset.card_image_le (hc2 w.1 w.2)
      _ = 2 * GS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsq : 0 ≤ Real.sqrt (2 * p) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (2 * p) ≤ 1 := by rw [Real.sqrt_le_one]; exact hq2
  calc μ {ω | W ⊆ Fault.supp (fun t => lab t (F' ω (pos t)))}
      ≤ μ (⋃ c ∈ Cs, {ω | T c ⊆ (F' ω).supp}) := measure_mono hEsub
    _ ≤ ∑ c ∈ Cs, μ {ω | T c ⊆ (F' ω).supp} := measure_biUnion_finset_le Cs _
    _ ≤ ∑ _c ∈ Cs, ENNReal.ofReal (p ^ GS.card) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Cs.card : ℝ) * p ^ GS.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * p) ^ GS.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hCscard (by positivity)
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * p) ^ W.card) := by
        apply ENNReal.ofReal_le_ofReal
        calc (2 * p) ^ GS.card = Real.sqrt (2 * p) ^ (2 * GS.card) := by
              rw [pow_mul, Real.sq_sqrt (by linarith)]
          _ ≤ Real.sqrt (2 * p) ^ W.card := pow_le_pow_of_le_one hsq hsq1 hWcard

/-! ## The noisy Kraus operator of the alternating circuit -/

theorem bkraus_mem (g : Gate V) (hg : GateOK g) (hb : BGate g) (x : Record) (y : V → Fin 2) :
    Gate.kraus x y g ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  cases g with
  | idle q => exact Submonoid.one_mem _
  | u1 q U => exact onQubit_mem q U hg.1
  | u2 q₁ q₂ U => exact onPair_mem hg.1 U hg.2.1
  | ctrl S U => exact (hg x).1
  | prep q => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | meas q l => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h

theorem bkraus_indep (g : Gate V) (hb : BGate g) (x : Record) (y y' : V → Fin 2) :
    Gate.kraus x y g = Gate.kraus x y' g := by
  cases g with
  | prep q => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | meas q l => rcases hb with h | ⟨_, h⟩ <;> simp [isPMI] at h
  | _ => rfl

theorem layerB_mem (L : List (Gate V)) (hok : ∀ g ∈ L, GateOK g) (x : Record) (y : V → Fin 2) :
    layerKraus (splitB L) x y ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  unfold layerKraus
  apply Submonoid.list_prod_mem
  intro M hM
  rw [List.mem_map] at hM
  obtain ⟨g, hg, rfl⟩ := hM
  obtain ⟨h1, h2⟩ := splitB_gate L hok g hg
  exact bkraus_mem g h1 h2 x y

theorem layerB_indep (L : List (Gate V)) (hok : ∀ g ∈ L, GateOK g) (x : Record) (y y' : V → Fin 2) :
    layerKraus (splitB L) x y = layerKraus (splitB L) x y' := by
  unfold layerKraus
  congr 1
  apply List.map_congr_left
  intro g hg
  exact bkraus_indep g (splitB_gate L hok g hg).2 x y y'

theorem pair_rel (L : List (Gate V)) (hL : LayerOK L) (x : Record) (y0 y1 : V → Fin 2)
    (P0 P1 : V → Pauli) :
    ∃ c, UM c ∧ (pauliOp P1 * layerKraus (splitB L) x y1) * (pauliOp P0 * layerKraus (splitA L) x y0) =
      c • (pauliOp (P1 + labL (splitB L) P0) * layerKraus L x y0) := by
  obtain ⟨hdisj, hcov, hok⟩ := hL
  have hBg : ∀ g ∈ splitB L, GateOK g ∧ BGate g := splitB_gate L hok
  set KB' := layerKraus (splitB L) x y0 with hKB'
  have hy : layerKraus (splitB L) x y1 = KB' := layerB_indep L hok x y1 y0
  have hK : KB' ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layerB_mem L hok x y0
  have hK' : KB'ᴴ * KB' = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
  obtain ⟨c₁, hc₁, h1⟩ := conjL (splitB L) hBg x y0 P0
  have h1' : KB' * pauliOp P0 * KB'ᴴ = c₁ • pauliOp (labL (splitB L) P0) := h1
  have hUM : UM c₁ := UM_of_conj hK h1'
  refine ⟨c₁ * ∏ v, psign (P1 v) (labL (splitB L) P0 v), hUM.mul (psign_UM _ _), ?_⟩
  rw [hy, layer_split L hdisj hok x y0]
  calc pauliOp P1 * KB' * (pauliOp P0 * layerKraus (splitA L) x y0)
      = pauliOp P1 * (KB' * pauliOp P0 * KB'ᴴ) * (KB' * layerKraus (splitA L) x y0) := by
        calc pauliOp P1 * KB' * (pauliOp P0 * layerKraus (splitA L) x y0)
            = pauliOp P1 * KB' * pauliOp P0 * (KB'ᴴ * KB') * layerKraus (splitA L) x y0 := by
              rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
    _ = (c₁ * ∏ v, psign (P1 v) (labL (splitB L) P0 v)) •
        (pauliOp (P1 + labL (splitB L) P0) * (KB' * layerKraus (splitA L) x y0)) := by
        rw [h1', Matrix.mul_smul, Matrix.smul_mul, pauliOp_mul, Matrix.smul_mul, smul_smul]

theorem KR_alt (Ls : List (List (Gate V))) (hLs : ∀ L ∈ Ls, LayerOK L) (f : ℕ → V → Pauli)
    (y : ℕ → V → Fin 2) (x : Record) :
    ∃ c, UM c ∧ KR (altList Ls) f y x =
      c • KR Ls (fun t => f (2 * t + 1) + labL (splitB (Ls.getD t [])) (f (2 * t)))
        (fun t => y (2 * t)) x := by
  induction Ls generalizing f y with
  | nil => exact ⟨1, UM_one, by simp [altList, KR_nil]⟩
  | cons L Ls ih =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih (fun L' hL' => hLs L' (List.mem_cons_of_mem _ hL'))
      (fun s => f (s + 1 + 1)) (fun s => y (s + 1 + 1))
    obtain ⟨c₂, hc₂, h₂⟩ := pair_rel L (hLs L (List.mem_cons_self ..)) x (y 0) (y 1) (f 0) (f 1)
    refine ⟨c₁ * c₂, hc₁.mul hc₂, ?_⟩
    rw [altList_cons, KR_cons, KR_cons, h₁, KR_cons]
    have eF : (fun t => f (2 * t + 1 + 1 + 1) + labL (splitB (Ls.getD t [])) (f (2 * t + 1 + 1))) =
        (fun t => (fun t => f (2 * t + 1) + labL (splitB ((L :: Ls).getD t [])) (f (2 * t))) (t + 1)) := by
      funext t
      simp only [List.getD_cons_succ]
      rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    have eY : (fun t => y (2 * t + 1 + 1)) = (fun t => (fun t => y (2 * t)) (t + 1)) := by
      funext t; simp only; rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    beta_reduce
    rw [eF, eY]
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.zero_add]
    simp only [Matrix.smul_mul, Matrix.mul_assoc, smul_mul_assoc, mul_assoc]
    rw [← Matrix.mul_assoc (pauliOp (f 1)), ← Matrix.mul_assoc (pauliOp (f 1) * _)]
    rw [show pauliOp (f 1) * layerKraus (splitB L) x (y 1) * pauliOp (f 0) * layerKraus (splitA L) x (y 0) =
      (pauliOp (f 1) * layerKraus (splitB L) x (y 1)) * (pauliOp (f 0) * layerKraus (splitA L) x (y 0))
      by simp only [Matrix.mul_assoc]]
    rw [h₂, Matrix.mul_smul, smul_smul]

/-! ## The alternating circuit is a well-formed Clifford circuit -/

theorem meas_none_of_not_pmi (g : Gate V) (h : isPMI g = false) : g.measLabel? = none := by
  cases g <;> simp_all [isPMI, Gate.measLabel?]

theorem idles_filterMap (g : Gate V) : (idles g).filterMap Gate.measLabel? = [] := by
  unfold idles
  rw [List.filterMap_map]
  apply List.filterMap_eq_nil_iff.mpr
  intro a _; rfl

theorem splitA_filterMap (L : List (Gate V)) :
    (splitA L).filterMap Gate.measLabel? = L.filterMap Gate.measLabel? := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    simp only [splitA, List.flatMap_cons, List.filterMap_append] at ih ⊢
    rw [ih]
    by_cases hp : isPMI g = true
    · rw [if_pos hp, show g :: L = [g] ++ L from rfl, List.filterMap_append]
    · rw [if_neg hp, idles_filterMap, List.nil_append, List.filterMap_cons,
        meas_none_of_not_pmi g (by simpa using hp)]

theorem splitB_filterMap (L : List (Gate V)) : (splitB L).filterMap Gate.measLabel? = [] := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    simp only [splitB, List.flatMap_cons, List.filterMap_append] at ih ⊢
    rw [ih, List.append_nil]
    by_cases hp : isPMI g = true
    · rw [if_pos hp, idles_filterMap]
    · rw [if_neg hp, List.filterMap_cons, meas_none_of_not_pmi g (by simpa using hp)]; rfl

theorem altList_filterMap (Ls : List (List (Gate V))) :
    (altList Ls).flatten.filterMap Gate.measLabel? = Ls.flatten.filterMap Gate.measLabel? := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    rw [altList_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons, List.filterMap_append,
      List.filterMap_append, List.filterMap_append, ih, splitA_filterMap, splitB_filterMap,
      List.nil_append]

theorem alt_measLabelList (C : Circuit V) : (alt C).measLabelList = C.measLabelList := by
  unfold Circuit.measLabelList
  exact altList_filterMap C.layers

theorem alt_measLabels (C : Circuit V) : (alt C).measLabels = C.measLabels := by
  unfold Circuit.measLabels; rw [alt_measLabelList]

theorem altList_take (Ls : List (List (Gate V))) (t : ℕ) :
    (altList Ls).take (2 * t) = altList (Ls.take t) := by
  induction Ls generalizing t with
  | nil => simp [altList]
  | cons L Ls ih =>
    cases t with
    | zero => simp [altList]
    | succ t =>
      rw [altList_cons, show 2 * (t + 1) = 2 * t + 1 + 1 by ring, List.take_succ_cons,
        List.take_succ_cons, ih, List.take_succ_cons, altList_cons]

theorem labelsBefore_sub (C : Circuit V) (t : ℕ) :
    C.labelsBefore t ⊆ (alt C).labelsBefore (2 * t + 1) := by
  intro l hl
  unfold Circuit.labelsBefore at hl ⊢
  rw [List.mem_toFinset] at hl ⊢
  rw [← altList_filterMap, ← altList_take] at hl
  have hpre : (altList C.layers).take (2 * t) <+: (altList C.layers).take (2 * t + 1) := by
    rw [show (altList C.layers).take (2 * t) = ((altList C.layers).take (2 * t + 1)).take (2 * t) by
      rw [List.take_take]; congr 1; omega]
    exact List.take_prefix _ _
  exact ((hpre.flatten).sublist.filterMap _).subset hl

theorem alt_prep_even (C : Circuit V) (t : ℕ) (v : V) :
    (alt C).IsPrepAt (2 * t) v ↔ C.IsPrepAt t v := by
  unfold Circuit.IsPrepAt
  rw [alt_even, mem_splitA]
  constructor
  · rintro ⟨g, hg, ⟨_, h⟩ | ⟨_, h⟩⟩
    · rw [h]; exact hg
    · obtain ⟨w, _, hw⟩ := mem_idles.mp h; cases hw
  · intro h; exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩

theorem alt_prep_odd (C : Circuit V) (t : ℕ) (v : V) : ¬ (alt C).IsPrepAt (2 * t + 1) v := by
  unfold Circuit.IsPrepAt
  rw [alt_odd, mem_splitB]
  rintro ⟨g, hg, ⟨h1, h2⟩ | ⟨_, h⟩⟩
  · subst h2; simp [isPMI] at h1
  · obtain ⟨w, _, hw⟩ := mem_idles.mp h; cases hw

theorem layerOK_of (C : Circuit V) (hC : C.IsCliffordCircuit) (t : ℕ) (ht : t < C.depth) :
    LayerOK (C.layerAt t) := by
  obtain ⟨⟨hwf, _⟩, hcl⟩ := hC
  obtain ⟨⟨h1, h2⟩, h3⟩ := hwf t ht
  refine ⟨h1, h2, fun g hg => ?_⟩
  have hw := h3 g hg
  have hc := hcl t g hg
  cases g with
  | idle q => trivial
  | prep q => trivial
  | meas q l => trivial
  | u1 q U => exact hc
  | u2 q₁ q₂ U => exact ⟨hw.1, hc⟩
  | ctrl S U =>
    intro x
    exact ⟨(hw.1 x).1, (hw.1 x).2, hc x⟩

theorem alt_clifford (C : Circuit V) (hC : C.IsCliffordCircuit) : (alt C).IsCliffordCircuit := by
  have hC' := hC
  obtain ⟨⟨hwf, hnd⟩, hcl⟩ := hC
  refine ⟨⟨fun s hs => ?_, by rw [alt_measLabelList]; exact hnd⟩, fun s g hg => ?_⟩
  · rw [alt_depth] at hs
    rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · have ht : t < C.depth := by omega
      obtain ⟨⟨h1, h2⟩, h3⟩ := hwf t ht
      rw [alt_even]
      refine ⟨⟨splitA_pairwise _ h1, splitA_cover _ h2⟩, fun g hg => ?_⟩
      obtain ⟨g', hg', h | h⟩ := mem_splitA.mp hg
      · obtain ⟨hp, rfl⟩ := h
        cases g <;> simp_all [isPMI, Circuit.gateWF]
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
    · have ht : t < C.depth := by omega
      obtain ⟨⟨h1, h2⟩, h3⟩ := hwf t ht
      rw [alt_odd]
      refine ⟨⟨splitB_pairwise _ h1, splitB_cover _ h2⟩, fun g hg => ?_⟩
      obtain ⟨g', hg', h | h⟩ := mem_splitB.mp hg
      · obtain ⟨hp, rfl⟩ := h
        have hw := h3 g hg'
        cases g with
        | idle q => trivial
        | prep q => trivial
        | meas q l => trivial
        | u1 q U => exact hw
        | u2 q₁ q₂ U => exact hw
        | ctrl S U =>
          refine ⟨hw.1, fun x y hxy => hw.2 x y fun l hl => hxy l (labelsBefore_sub C t hl)⟩
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
  · rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · rw [alt_even] at hg
      obtain ⟨g', hg', h | h⟩ := mem_splitA.mp hg
      · obtain ⟨_, rfl⟩ := h; exact hcl t g hg'
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
    · rw [alt_odd] at hg
      obtain ⟨g', hg', h | h⟩ := mem_splitB.mp hg
      · obtain ⟨_, rfl⟩ := h; exact hcl t g hg'
      · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial

theorem alt_alternating (C : Circuit V) : (alt C).IsAlternatingForm := by
  intro s _
  rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
  · refine ⟨fun _ g hg => ?_, fun hodd => absurd hodd (Nat.not_odd_iff_even.mpr (even_two_mul t))⟩
    rw [alt_even] at hg
    obtain ⟨g', hg', h | h⟩ := mem_splitA.mp hg
    · obtain ⟨hp, rfl⟩ := h
      cases g <;> simp_all [isPMI, Gate.IsPrepMeasIdle]
    · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial
  · refine ⟨fun hev => absurd hev (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one t)), fun _ g hg => ?_⟩
    rw [alt_odd] at hg
    obtain ⟨g', hg', h | h⟩ := mem_splitB.mp hg
    · obtain ⟨hp, rfl⟩ := h
      cases g <;> simp_all [isPMI, Gate.IsUnitaryGate]
    · obtain ⟨w, _, rfl⟩ := mem_idles.mp h.2; trivial

/-! ## The fault on `C` and the channel identity -/

theorem lt2 (C : Circuit V) (t : ℕ) (ht : t < C.depth) : 2 * t < (alt C).depth := by
  rw [alt_depth]; omega

theorem lt2' (C : Circuit V) (t : ℕ) (ht : t < C.depth) : 2 * t + 1 < (alt C).depth := by
  rw [alt_depth]; omega

noncomputable def Fcon (C : Circuit V) (F' : Fault (alt C).depth V) : Fault C.depth V :=
  fun t => F' ⟨2 * t.val + 1, lt2' C t.val t.isLt⟩ +
    labL (splitB (C.layerAt t.val)) (F' ⟨2 * t.val, lt2 C t.val t.isLt⟩)

theorem layers_ok (C : Circuit V) (hC : C.IsCliffordCircuit) : ∀ L ∈ C.layers, LayerOK L := by
  intro L hL
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hL
  have := layerOK_of C hC i hi
  unfold Circuit.layerAt at this
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem kraus_rel (C : Circuit V) (hC : C.IsCliffordCircuit) (F' : Fault (alt C).depth V)
    (X : Record) (y' : Fin (alt C).depth → V → Fin 2) :
    ∃ c, UM c ∧ (alt C).noisyKraus F' X y' =
      c • C.noisyKraus (Fcon C F') X (fun t => y' ⟨2 * t.val, lt2 C t.val t.isLt⟩) := by
  obtain ⟨c, hc, h⟩ := KR_alt C.layers (layers_ok C hC) (InflK.extF F') (InflK.extY y') X
  refine ⟨c, hc, ?_⟩
  rw [InflK.noisyKraus_eq (alt C) F' X y', InflK.noisyKraus_eq C _ X _]
  have e1 : KR (alt C).layers (InflK.extF F') (InflK.extY y') X =
      KR (altList C.layers) (InflK.extF F') (InflK.extY y') X := rfl
  rw [e1, h]
  apply congrArg (c • ·)
  apply KR_congr
  · intro s hs
    have hs' : s < C.depth := hs
    rw [show InflK.extF (Fcon C F') s = Fcon C F' ⟨s, hs'⟩ from dif_pos hs']
    simp only [InflK.extF, dif_pos (lt2' C s hs'), dif_pos (lt2 C s hs'), Fcon]
    rfl
  · intro s hs
    have hs' : s < C.depth := hs
    rw [show InflK.extY (fun t : Fin C.depth => y' ⟨2 * t.val, lt2 C t.val t.isLt⟩) s =
      y' ⟨2 * s, lt2 C s hs'⟩ from dif_pos hs']
    exact dif_pos (lt2 C s hs')

open Classical in
theorem branch_alt (C : Circuit V) (hC : C.IsCliffordCircuit) (F' : Fault (alt C).depth V)
    (X : Record) (ρ : Op V) :
    (∑ y' : Fin (alt C).depth → V → Fin 2,
      if (∀ s v, y' s v ≠ 0 → (alt C).IsPrepAt s v) then conj ((alt C).noisyKraus F' X y') ρ
      else 0) =
    ∑ y : Fin C.depth → V → Fin 2,
      if (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) then conj (C.noisyKraus (Fcon C F') X y) ρ else 0 := by
  let yR : (Fin (alt C).depth → V → Fin 2) → (Fin C.depth → V → Fin 2) :=
    fun y' t => y' ⟨2 * t.val, lt2 C t.val t.isLt⟩
  have step1 : ∀ y' : Fin (alt C).depth → V → Fin 2,
      (if (∀ s v, y' s v ≠ 0 → (alt C).IsPrepAt s v) then conj ((alt C).noisyKraus F' X y') ρ
        else 0) =
      (if (∀ s v, y' s v ≠ 0 → (alt C).IsPrepAt s v) then
        conj (C.noisyKraus (Fcon C F') X (yR y')) ρ else 0) := by
    intro y'
    obtain ⟨c, hc, h⟩ := kraus_rel C hC F' X y'
    rw [h, conj_UM hc]
  rw [Finset.sum_congr rfl fun y' _ => step1 y']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hD := alt_depth C
  let yE : (Fin C.depth → V → Fin 2) → (Fin (alt C).depth → V → Fin 2) := fun y s =>
    if h : s.val % 2 = 0 then y ⟨s.val / 2, by have := s.isLt; omega⟩ else fun _ => 0
  apply Finset.sum_bij' (fun y' _ => yR y') (fun y _ => yE y)
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    intro t v hne
    exact (alt_prep_even C t.val v).mp (hy' ⟨2 * t.val, lt2 C t.val t.isLt⟩ v hne)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro s v hne
    simp only [yE] at hne
    split_ifs at hne with hev
    · have := hy _ v hne
      have e : 2 * (s.val / 2) = s.val := by omega
      rw [← e]
      exact (alt_prep_even C _ v).mpr this
    · exact absurd rfl hne
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    funext s v
    simp only [yE, yR]
    split_ifs with hev
    · congr 1
      apply Fin.ext
      simp only
      omega
    · by_contra hne
      have := hy' s v (Ne.symm hne)
      obtain ⟨k, hk⟩ : ∃ k, s.val = 2 * k + 1 := ⟨s.val / 2, by omega⟩
      rw [hk] at this
      exact alt_prep_odd C k v this
  · intro y _
    funext t v
    simp only [yE, yR]
    rw [dif_pos (by omega)]
    congr 2
    first
    | omega
    | (apply Fin.ext; simp only; omega)
  · intro y' _
    rfl

theorem channel_alt (C : Circuit V) (hC : C.IsCliffordCircuit) (F' : Fault (alt C).depth V) :
    C.noisyChannel (Fcon C F') =
      restrictChannel (Function.Embedding.refl V) ((alt C).noisyChannel F') := by
  funext ρ
  rw [restrict_refl]
  have hlab := alt_measLabels C
  let e : ((alt C).measLabels → Fin 2) ≃ (C.measLabels → Fin 2) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight (fun l => by rw [hlab])) (Equiv.refl _)
  have hext : ∀ x', (alt C).extLabels x' = C.extLabels (e x') := by
    intro x'
    funext l
    unfold Circuit.extLabels
    by_cases h : l ∈ C.measLabels
    · have h' : l ∈ (alt C).measLabels := by rw [hlab]; exact h
      rw [dif_pos h', dif_pos h]
      rfl
    · have h' : l ∉ (alt C).measLabels := by rw [hlab]; exact h
      rw [dif_neg h', dif_neg h]
  unfold Circuit.noisyChannel Circuit.noisyBranch
  symm
  rw [Finset.sum_congr rfl fun x' _ => branch_alt C hC F' ((alt C).extLabels x') ρ]
  simp only [hext]
  exact Fintype.sum_equiv e _ _ (fun x' => rfl)


/-! ## The propagated interior noise, by propagation depth -/

variable (C R)

/-- the pieces of propagation depth `k + 1`, after `i` of their steps -/
noncomputable def stage (F₀ : Fault C.depth V) (k i : ℕ) : Fault C.depth V := fun s v =>
  ∑ j : Fin m, (if s.val + (k + 1) = bnd R j + i ∧ k + 2 ≤ (R j).Δ then
    iterOm C (R j).Ω (bnd R j - (k + 1)) i (restr (R j).Ω (InflK.extF F₀ (bnd R j - (k + 1)))) v
    else Pauli.I)

noncomputable def labS (k i : ℕ) (s : Fin C.depth) (P : V → Pauli) : V → Pauli := fun v =>
  ∑ j : Fin m, (if s.val + (k + 1) = bnd R j + (i + 1) ∧ k + 2 ≤ (R j).Δ then
    labOm (R j).Ω (C.layerAt s.val) (restr (R j).Ω P) v else Pauli.I)

theorem sum_ne_I {ι : Type*} (S : Finset ι) (g : ι → Pauli) (h : ∑ i ∈ S, g i ≠ Pauli.I) :
    ∃ i ∈ S, g i ≠ Pauli.I := by
  by_contra hcon; push Not at hcon; exact h (sum_I S g hcon)

theorem sum_single {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → Pauli) (i₀ : ι) (hi₀ : i₀ ∈ S)
    (h : ∀ i ∈ S, i ≠ i₀ → g i = Pauli.I) : ∑ i ∈ S, g i = g i₀ := by
  rw [Finset.sum_eq_single i₀ h (fun h' => absurd hi₀ h')]

variable {C R}

theorem stage_zero_supp (F₀ : Fault C.depth V) (k : ℕ) :
    (stage C R F₀ k 0).supp ⊆ F₀.supp := by
  intro w hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  unfold stage at hw
  obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hw
  split_ifs at hj with hc
  · simp only [iterOm, restr] at hj
    split_ifs at hj with hv
    · have hs : bnd R j - (k + 1) = w.1.val := by omega
      rw [hs] at hj
      simp only [InflK.extF, dif_pos w.1.isLt] at hj
      exact hj
    · exact absurd rfl hj
  · exact absurd rfl hj

section stages

variable (hdisj : PairwiseDisjointRects R) (hΔ : ∀ j, 1 ≤ (R j).Δ)
  (hRg : ∀ j : Fin m, ∀ s, (R j).t ≤ s → s < (R j).t + (R j).Δ → ∀ g ∈ C.layerAt s, RGate (R j).Ω g)

def posS (s : Fin C.depth) : Fin C.depth := ⟨s.val - 1, by have := s.isLt; omega⟩

include hdisj hΔ hRg in
theorem stage_succ (F₀ : Fault C.depth V) (k i : ℕ) (hi : i ≤ k) (s : Fin C.depth) :
    stage C R F₀ k (i + 1) s = labS C R k i s (stage C R F₀ k i (posS s)) := by
  have hps : (posS s).val = s.val - 1 := rfl
  funext v
  unfold stage labS
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hc
  · have hb : k + 1 ≤ bnd R j := by unfold bnd; omega
    have hs : bnd R j - (k + 1) + 1 + i = s.val := by omega
    rw [iterOm_succ, hs]
    congr 2
    funext u
    simp only [restr]
    split_ifs with hu
    · rw [sum_single _ _ j (Finset.mem_univ j)]
      · rw [if_pos ⟨by simp [posS]; omega, hc.2⟩]
      · intro j' _ hj'
        split_ifs with hc'
        · by_contra hne
          have hu' : u ∈ (R j').Ω := by
            by_contra hu'
            exact hne (iter_supp C _ _ _ (fun k' hk' => hRg j' _ (by unfold bnd at *; omega)
              (by unfold bnd at *; omega)) _ (restr_supp _ _) u hu')
          have m1 : (R j').Mem (posS s).val u := ⟨by simp [posS]; unfold bnd at hc'; omega,
            by simp [posS]; unfold bnd at hc'; omega, hu'⟩
          have m2 : (R j).Mem (posS s).val u := ⟨by simp [posS]; unfold bnd at hc; omega,
            by simp [posS]; unfold bnd at hc; omega, hu⟩
          exact hj' (eq_of_mem hdisj m1 m2)
        · rfl
    · exact iter_supp C _ _ _ (fun k' hk' => hRg j _ (by unfold bnd at *; omega)
        (by unfold bnd at *; omega)) _ (restr_supp _ _) u hu
  · rfl

variable (C R) in
open Classical in
noncomputable def cellS (k i : ℕ) (s : Fin C.depth) (v : V) : Finset V :=
  if h : ∃ j : Fin m, s.val + (k + 1) = bnd R j + (i + 1) ∧ k + 2 ≤ (R j).Δ ∧ v ∈ (R j).Ω then
    cellOf ((C.layerAt s.val).filter fun g => decide (g.support ⊆ (R h.choose).Ω)) v
  else {v}

theorem cellOf_sub (gs : List (Gate V)) (Ω₀ : Finset V) (hgs : ∀ g ∈ gs, g.support ⊆ Ω₀) (v : V)
    (hv : v ∈ Ω₀) : cellOf gs v ⊆ Ω₀ := by
  unfold cellOf
  split
  · rename_i g hg
    split_ifs
    · simpa using hv
    · exact hgs g (List.mem_of_find?_eq_some hg)
  · simpa using hv

include hdisj hΔ in
theorem act_unique (k i : ℕ) (hi : i ≤ k) (s : Fin C.depth) (v : V) (j j' : Fin m)
    (h : s.val + (k + 1) = bnd R j + (i + 1) ∧ k + 2 ≤ (R j).Δ ∧ v ∈ (R j).Ω)
    (h' : s.val + (k + 1) = bnd R j' + (i + 1) ∧ k + 2 ≤ (R j').Δ ∧ v ∈ (R j').Ω) : j = j' := by
  apply eq_of_mem hdisj (s := s.val) (v := v)
  · exact ⟨by unfold bnd at h; omega, by unfold bnd at h; omega, h.2.2⟩
  · exact ⟨by unfold bnd at h'; omega, by unfold bnd at h'; omega, h'.2.2⟩

include hRg in
theorem filt_ok (j : Fin m) (s : ℕ) (hs1 : (R j).t ≤ s) (hs2 : s < (R j).t + (R j).Δ) :
    ∀ g ∈ (C.layerAt s).filter (fun g => decide (g.support ⊆ (R j).Ω)), GateOK g ∧ BGate g := by
  intro g hg
  rw [List.mem_filter] at hg
  have hsub : g.support ⊆ (R j).Ω := by simpa using hg.2
  obtain ⟨h1, h2, _⟩ := hRg j s hs1 hs2 g hg.1
  exact ⟨h1, h2 hsub⟩

variable (hpart : ∀ s, (C.layerAt s).Pairwise (fun a b => Disjoint a.support b.support))

include hdisj hΔ hRg hpart in
theorem cellS_props (k i : ℕ) (hi : i ≤ k) (s : Fin C.depth) :
    (∀ v, v ∈ cellS C R k i s v) ∧ (∀ v, (cellS C R k i s v).card ≤ 2) ∧
    (∀ v u, u ∈ cellS C R k i s v → cellS C R k i s u = cellS C R k i s v) ∧
    (∀ P v, labS C R k i s P v ≠ Pauli.I → ∃ u ∈ cellS C R k i s v, P u ≠ Pauli.I) := by
  have hb : ∀ j : Fin m, s.val + (k + 1) = bnd R j + (i + 1) → k + 2 ≤ (R j).Δ →
      (R j).t ≤ s.val ∧ s.val < (R j).t + (R j).Δ := by
    intro j h1 h2; unfold bnd at h1; constructor <;> omega
  have hpf : ∀ Ω₀ : Finset V, ((C.layerAt s.val).filter fun g => decide (g.support ⊆ Ω₀)).Pairwise
      (fun a b => Disjoint a.support b.support) := fun Ω₀ => (hpart s.val).filter _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    unfold cellS
    split_ifs
    · exact cell_mem _ v
    · simp
  · intro v
    unfold cellS
    split_ifs with h
    · obtain ⟨h1, h2, _⟩ := h.choose_spec
      exact cell_card _ (filt_ok hRg _ _ (hb _ h1 h2).1 (hb _ h1 h2).2) v
    · simp
  · intro v u hu
    unfold cellS at hu ⊢
    split_ifs at hu with h
    · obtain ⟨h1, h2, h3⟩ := h.choose_spec
      have hsub : ∀ g ∈ (C.layerAt s.val).filter (fun g => decide (g.support ⊆ (R h.choose).Ω)),
          g.support ⊆ (R h.choose).Ω := by
        intro g hg; rw [List.mem_filter] at hg; simpa using hg.2
      have huΩ := cellOf_sub _ _ hsub v h3 hu
      have hu' : ∃ j : Fin m, s.val + (k + 1) = bnd R j + (i + 1) ∧ k + 2 ≤ (R j).Δ ∧
          u ∈ (R j).Ω := ⟨h.choose, h1, h2, huΩ⟩
      rw [dif_pos hu', dif_pos h]
      have := act_unique hdisj hΔ k i hi s u hu'.choose h.choose hu'.choose_spec ⟨h1, h2, huΩ⟩
      rw [this]
      exact cell_eq _ (hpf _) v u hu
    · rw [Finset.mem_singleton] at hu; rw [hu]
  · intro P v hv
    unfold labS at hv
    obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hv
    split_ifs at hj with hc
    · have hRgs := hRg j s.val (hb j hc.1 hc.2).1 (hb j hc.1 hc.2).2
      have hsupp := (move_layer (R j).Ω _ hRgs (restr (R j).Ω P) (restr_supp _ _) z0 y0).2
      have hvΩ : v ∈ (R j).Ω := by
        by_contra hvn; exact hj (hsupp v hvn)
      have hact : ∃ j : Fin m, s.val + (k + 1) = bnd R j + (i + 1) ∧ k + 2 ≤ (R j).Δ ∧
          v ∈ (R j).Ω := ⟨j, hc.1, hc.2, hvΩ⟩
      unfold cellS
      rw [dif_pos hact]
      have hch := act_unique hdisj hΔ k i hi s v hact.choose j hact.choose_spec ⟨hc.1, hc.2, hvΩ⟩
      rw [hch]
      obtain ⟨u, hu, hPu⟩ := cell_lc _ (filt_ok hRg _ _ (hb j hc.1 hc.2).1 (hb j hc.1 hc.2).2)
        (hpf _) (restr (R j).Ω P) v hj
      refine ⟨u, hu, ?_⟩
      simp only [restr] at hPu
      split_ifs at hPu
      · exact hPu
      · exact absurd rfl hPu
    · exact absurd rfl hj

include hdisj hΔ hRg hpart in
theorem stage_ls {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp0 : 0 ≤ p) (F : Ω → Fault C.depth V) (hF : IsLocalStochastic μ F p) (k : ℕ) :
    ∀ i ≤ k + 1, IsLocalStochastic μ (fun ω => stage C R (F ω) k i)
      ((fun x : ℝ => Real.sqrt (2 * x))^[i] p) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact (FTOneShotEnt.lemma_2_4_2 C.depth μ).1 F _ p hF
      ((measurable_of_countable (fun F₀ : Fault C.depth V => stage C R F₀ k 0)).comp hF.1)
      (fun ω => stage_zero_supp (F ω) k)
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have heq : (fun ω => stage C R (F ω) k (i + 1)) =
        fun ω t => labS C R k i t (stage C R (F ω) k i (posS t)) := by
      funext ω t
      exact stage_succ hdisj hΔ hRg (F ω) k i (by omega) t
    rw [heq, Function.iterate_succ_apply']
    have hprops := fun t => cellS_props hdisj hΔ hRg hpart k i (by omega) t
    apply ls_cells2 μ (fun ω => stage C R (F ω) k i) _ (CP.iter_nonneg p hp0 i) h1 posS
      (labS C R k i) _ (cellS C R k i)
      (fun t v => (hprops t).1 v) (fun t v => (hprops t).2.1 v) (fun t v u hu => (hprops t).2.2.1 v u hu)
      (fun t P v hv => (hprops t).2.2.2 P v hv)
    intro t t' hpos ht ht'
    have hact : ∀ t : Fin C.depth, (∃ P v, labS C R k i t P v ≠ Pauli.I) → 1 ≤ t.val := by
      intro t ⟨P, v, h⟩
      unfold labS at h
      obtain ⟨j, _, hj⟩ := sum_ne_I _ _ h
      split_ifs at hj with hc
      · unfold bnd at hc; omega
      · exact absurd rfl hj
    have e1 := hact t ht
    have e2 := hact t' ht'
    have : t.val - 1 = t'.val - 1 := by
      have := congrArg Fin.val hpos
      simpa [posS] using this
    exact Fin.ext (by omega)

theorem list_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → M) :
    ((List.range N).map g).sum = ∑ i ∈ Finset.range N, g i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

variable (C R) in
open Classical in
/-- the noise outside the interiors -/
noncomputable def G1 (F₀ : Fault C.depth V) : Fault C.depth V := fun s v =>
  if ∃ j : Fin m, j.val < m ∧ (R j).InInterior s.val v then Pauli.I else F₀ s v

include hΔ in
theorem cutF_decomp (Δmax : ℕ) (hle : ∀ j, (R j).Δ ≤ Δmax) (F₀ : Fault C.depth V)
    (s : Fin C.depth) (v : V) :
    cutF C R (InflK.extF F₀) m s.val v =
      G1 C R F₀ s v + ∑ k : Fin Δmax, stage C R F₀ k.val (k.val + 1) s v := by
  unfold cutF
  congr 1
  · simp only [G1, InflK.extF, dif_pos s.isLt]
  · unfold stage
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : s.val = bnd R j
    · rw [if_pos ⟨j.isLt, hs⟩]
      have hb : (R j).t + (R j).Δ - 1 = bnd R j := rfl
      unfold Qj
      rw [list_sum_range, Finset.sum_apply]
      rw [← Finset.sum_range_reflect]
      rw [Fin.sum_univ_eq_sum_range (fun k => if s.val + (k + 1) = bnd R j + (k + 1) ∧
        k + 2 ≤ (R j).Δ then iterOm C (R j).Ω (bnd R j - (k + 1)) (k + 1)
          (restr (R j).Ω (InflK.extF F₀ (bnd R j - (k + 1)))) v else Pauli.I) Δmax]
      simp only [pauliI_zero]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range Δmax).filter (fun k => s.val + (k + 1) = bnd R j + (k + 1) ∧
          k + 2 ≤ (R j).Δ) = Finset.range ((R j).Δ - 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        have := hle j
        constructor
        · rintro ⟨_, _, h⟩; omega
        · intro h; exact ⟨by omega, by omega, by omega⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hΔj := hΔ j
      rw [show (R j).t + ((R j).Δ - 1 - 1 - k) = bnd R j - (k + 1) by unfold bnd; omega,
        show (R j).t + (R j).Δ - 1 - (bnd R j - (k + 1)) = k + 1 by unfold bnd; omega]
    · rw [if_neg (fun h => hs h.2)]
      symm
      apply sum_I
      intro k _
      rw [if_neg (fun h => hs (by omega))]

end stages

end multi

end Cl

open Cl in
theorem lemma514 {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsCliffordCircuit) {m : ℕ} (hm : 0 < m) (R : Fin m → Rect V)
    (hdisj : PairwiseDisjointRects R) (hR : ∀ j, (R j).IsUnitaryFor C)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) :
    let Δ : ℕ := Finset.univ.sup fun j => (R j).Δ
    ∃ F' : Ω → Fault C.depth V,
      IsLocalStochastic μ F'
        (2 * (Δ : ℝ) ^ (1 / 2 : ℝ) *
          (2 * p ^ ((2 : ℝ) ^ (-((Δ : ℝ) - 1)))) ^ (1 / (2 * (Δ : ℝ)))) ∧
      (∀ ω, C.noisyChannel (F ω) = C.noisyChannel (F' ω)) ∧
      ∀ ω j, ∀ w ∈ (F' ω).supp, ¬ (R j).InInterior w.1.val w.2 := by
  intro Δ
  have hval : ∀ j, (R j).IsValidFor C := fun j => (hR j).1
  have hΔ : ∀ j, 1 ≤ (R j).Δ := fun j => (hval j).1
  have hRg : ∀ j : Fin m, ∀ s, (R j).t ≤ s → s < (R j).t + (R j).Δ →
      ∀ g ∈ C.layerAt s, RGate (R j).Ω g := fun j s h1 h2 g hg => rgate_of hC (R j) (hR j) s h1 h2 g hg
  have hpart : ∀ s, (C.layerAt s).Pairwise (fun a b => Disjoint a.support b.support) := by
    intro s
    by_cases hs : s < C.depth
    · exact (Alt.layerOK_of C hC s hs).1
    · have : C.layerAt s = [] := by
        unfold Circuit.layerAt; rw [List.getD_eq_default]; simp [Circuit.depth] at hs ⊢; omega
      rw [this]; exact List.Pairwise.nil
  have hle : ∀ j, (R j).Δ ≤ Δ := fun j => Finset.le_sup (f := fun j => (R j).Δ) (Finset.mem_univ j)
  have hΔpos : 1 ≤ Δ := le_trans (hΔ ⟨0, hm⟩) (hle _)
  refine ⟨fun ω => toFault (cutF C R (InflK.extF (F ω)) m), ?_,
    fun ω => channel_cut hC hdisj hR (F ω) m le_rfl, ?_⟩
  rotate_left
  · intro ω j w hw hint
    have hw' : cutF C R (InflK.extF (F ω)) m w.1.val w.2 ≠ Pauli.I := by
      have := hw
      simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    exact hw' (cutF_int hdisj hΔ hRg _ j w.1.val w.2 hint)
  -- local stochasticity
  set B : ℝ := 2 * p ^ ((2 : ℝ) ^ (-((Δ : ℝ) - 1))) with hBdef
  have hexp0 : 0 < (2 : ℝ) ^ (-((Δ : ℝ) - 1)) := by positivity
  have hexp1 : (2 : ℝ) ^ (-((Δ : ℝ) - 1)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔpos
    linarith
  have hpB : p ≤ B := by
    have : p ≤ p ^ ((2 : ℝ) ^ (-((Δ : ℝ) - 1))) := by
      rcases eq_or_lt_of_le hp0 with h0 | h0
      · subst h0; rw [Real.zero_rpow (by positivity)]
      · calc p = p ^ (1 : ℝ) := (Real.rpow_one p).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 hp1 hexp1
    have : 0 ≤ p ^ ((2 : ℝ) ^ (-((Δ : ℝ) - 1))) := by positivity
    linarith
  have hB0 : 0 ≤ B := le_trans hp0 hpB
  have hG1 : IsLocalStochastic μ (fun ω => G1 C R (F ω)) p := by
    refine (FTOneShotEnt.lemma_2_4_2 C.depth μ).1 F (fun ω => G1 C R (F ω)) p hF
      (by exact (measurable_of_countable (fun F₀ : Fault C.depth V => G1 C R F₀)).comp hF.1) ?_
    intro ω w hw
    have hw' : G1 C R (F ω) w.1 w.2 ≠ Pauli.I := by simpa [Fault.supp] using hw
    simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold G1 at hw'
    split_ifs at hw' with h
    · exact absurd rfl hw'
    · exact hw'
  have hH : ∀ k : Fin Δ, IsLocalStochastic μ (fun ω => stage C R (F ω) k.val (k.val + 1)) B := by
    intro k
    have hst := stage_ls hdisj hΔ hRg hpart μ p hp0 F hF k.val (k.val + 1) le_rfl
    by_cases hk : k.val + 2 ≤ Δ
    · refine L512.ls_mono μ _ hst (CP.iter_nonneg p hp0 _) ?_
      refine le_trans (L512.iter_bound p hp0 _) ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hexp : (2 : ℝ) ^ (-((Δ : ℝ) - 1)) ≤ (2 : ℝ) ^ (-(((k.val + 1 : ℕ) : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : ((k.val + 1 : ℕ) : ℝ) + 1 ≤ (Δ : ℝ) := by exact_mod_cast (by omega : k.val + 1 + 1 ≤ Δ)
        linarith
      rcases eq_or_lt_of_le hp0 with h0 | h0
      · subst h0; rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
      · exact Real.rpow_le_rpow_of_exponent_ge h0 hp1 hexp
    · -- no rectangle is deep enough: the noise vanishes
      have hz : ∀ ω, stage C R (F ω) k.val (k.val + 1) = fun _ _ => Pauli.I := by
        intro ω
        funext s v
        unfold stage
        apply sum_I
        intro j _
        rw [if_neg]
        rintro ⟨_, h⟩
        have := hle j
        omega
      have h0 : IsLocalStochastic μ (fun ω => stage C R (F ω) k.val (k.val + 1)) p := by
        refine (FTOneShotEnt.lemma_2_4_2 C.depth μ).1 F (fun ω => stage C R (F ω) k.val (k.val + 1))
          p hF (by exact (measurable_of_countable (fun F₀ : Fault C.depth V =>
            stage C R F₀ k.val (k.val + 1))).comp hF.1) ?_
        intro ω w hw
        have hw' : stage C R (F ω) k.val (k.val + 1) w.1 w.2 ≠ Pauli.I := by
          simpa [Fault.supp] using hw
        rw [hz ω] at hw'
        exact absurd rfl hw'
      exact L512.ls_mono μ _ h0 hp0 hpB
  have hG2 := (FTOneShotEnt.lemma_2_4_2 C.depth μ).2.2 Δ (by omega)
    (fun k ω => stage C R (F ω) k.val (k.val + 1)) (fun _ => B) (fun _ => hB0) hH
  set q : ℝ := (Δ : ℝ) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun _ : Fin Δ => B ^ (1 / (Δ : ℝ))) with hq
  have hq' : q = (Δ : ℝ) * B ^ (1 / (Δ : ℝ)) := by
    rw [hq]
    congr 1
    exact le_antisymm (Finset.sup'_le _ _ (fun i _ => le_rfl))
      (Finset.le_sup' (fun _ : Fin Δ => B ^ (1 / (Δ : ℝ))) (Finset.mem_univ ⟨0, by omega⟩))
  have hq0 : 0 ≤ q := by rw [hq']; positivity
  have h3 := (FTOneShotEnt.lemma_2_4_2 C.depth μ).2.2 2 (by norm_num)
    ![fun ω => G1 C R (F ω), fun ω t v => ∑ k : Fin Δ, stage C R (F ω) k.val (k.val + 1) t v]
    ![p, q] (fun i => by fin_cases i <;> simp [hp0, hq0])
    (fun i => by
      fin_cases i
      · exact hG1
      · exact hG2)
  have hsum : (fun ω t v => ∑ i, (![fun ω => G1 C R (F ω),
      fun ω t v => ∑ k : Fin Δ, stage C R (F ω) k.val (k.val + 1) t v] :
        Fin 2 → Ω → Fault C.depth V) i ω t v) =
      fun ω => toFault (cutF C R (InflK.extF (F ω)) m) := by
    funext ω t v
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, toFault]
    rw [cutF_decomp hΔ Δ hle (F ω) t v]
  rw [hsum] at h3
  refine L512.ls_mono μ _ h3 ?_ ?_
  · apply mul_nonneg (by norm_num)
    exact le_trans (by positivity) (Finset.le_sup' (fun i : Fin 2 => (![p, q] i) ^ (1 / ((2 : ℕ) : ℝ)))
      (Finset.mem_univ 0))
  · have hBq : B ^ (1 / (Δ : ℝ)) ≥ p := by
      by_cases hB1 : B ≤ 1
      · rcases eq_or_lt_of_le hB0 with h0 | h0
        · have : p = 0 := by linarith
          rw [this]; positivity
        · calc p ≤ B := hpB
            _ = B ^ (1 : ℝ) := (Real.rpow_one B).symm
            _ ≤ B ^ (1 / (Δ : ℝ)) := by
                apply Real.rpow_le_rpow_of_exponent_ge h0 hB1
                rw [div_le_one (by positivity)]
                exact_mod_cast hΔpos
      · push Not at hB1
        calc p ≤ 1 := hp1
          _ ≤ B ^ (1 / (Δ : ℝ)) := Real.one_le_rpow hB1.le (by positivity)
    have hpq : p ≤ q := by
      rw [hq']
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔpos
      nlinarith [Real.rpow_nonneg hB0 (1 / (Δ : ℝ))]
    have hfin : ∀ i : Fin 2, (![p, q] i) ^ (1 / ((2 : ℕ) : ℝ)) ≤ q ^ (1 / 2 : ℝ) := by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Nat.cast_ofNat]
        exact Real.rpow_le_rpow hp0 hpq (by norm_num)
      · simp
    calc ((2 : ℕ) : ℝ) * Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
          (fun i : Fin 2 => (![p, q] i) ^ (1 / ((2 : ℕ) : ℝ)))
        ≤ 2 * q ^ (1 / 2 : ℝ) := by
          push_cast
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sup'_le _ _ (fun i _ => hfin i)
      _ = 2 * (Δ : ℝ) ^ (1 / 2 : ℝ) * B ^ (1 / (2 * (Δ : ℝ))) := by
          rw [hq', Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB0, mul_assoc]
          congr 2
          field_simp

namespace Sub

open Matrix CP L512 InflK Alt Cl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Operators on disjoint qubits commute -/

theorem supp_comm {S T : Finset V} {A B : Op V} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B)
    (hST : Disjoint S T) : A * B = B * A := by
  obtain ⟨MA, hMA⟩ := hA
  obtain ⟨MB, hMB⟩ := hB
  ext i k
  simp only [Matrix.mul_apply]
  set j1 : V → Fin 2 := fun v => if v ∈ S then k v else i v with hj1
  set j2 : V → Fin 2 := fun v => if v ∈ T then k v else i v with hj2
  have hTS : ∀ v, v ∈ T → v ∉ S := fun v hv hS => Finset.disjoint_left.mp hST hS hv
  rw [Finset.sum_eq_single j1, Finset.sum_eq_single j2]
  · rw [hMA, hMB, hMB, hMA]
    have e1 : (fun v : S => j1 v.1) = fun v => k v.1 := funext fun v => by simp [hj1, v.2]
    have e2 : (fun v : T => j1 v.1) = fun v => i v.1 := funext fun v => by simp [hj1, hTS v.1 v.2]
    have e3 : (fun v : T => j2 v.1) = fun v => k v.1 := funext fun v => by simp [hj2, v.2]
    have e4 : (fun v : S => j2 v.1) = fun v => i v.1 := funext fun v => by
      have : v.1 ∉ T := fun h => hTS v.1 h v.2
      simp [hj2, this]
    have c1 : ∀ v, v ∉ S → i v = j1 v := by intro v hv; simp [hj1, hv]
    have c2 : ∀ v, v ∉ T → i v = j2 v := by intro v hv; simp [hj2, hv]
    have c3 : (∀ v, v ∉ T → j1 v = k v) ↔ (∀ v, v ∉ S → v ∉ T → i v = k v) := by
      constructor
      · intro h v hS hT; have := h v hT; simpa [hj1, hS] using this
      · intro h v hT
        by_cases hS : v ∈ S
        · simp [hj1, hS]
        · simp [hj1, hS, h v hS hT]
    have c4 : (∀ v, v ∉ S → j2 v = k v) ↔ (∀ v, v ∉ S → v ∉ T → i v = k v) := by
      constructor
      · intro h v hS hT; have := h v hS; simpa [hj2, hT] using this
      · intro h v hS
        by_cases hT : v ∈ T
        · simp [hj2, hT]
        · simp [hj2, hT, h v hS hT]
    rw [if_pos c1, if_pos c2, e1, e2, e3, e4]
    by_cases hc : ∀ v, v ∉ S → v ∉ T → i v = k v
    · rw [if_pos (c3.mpr hc), if_pos (c4.mpr hc)]; ring
    · rw [if_neg (fun h => hc (c3.mp h)), if_neg (fun h => hc (c4.mp h))]; ring
  · intro j _ hj
    obtain ⟨v, hv⟩ : ∃ v, j v ≠ j2 v := by
      by_contra h; push Not at h; exact hj (funext h)
    by_cases hvT : v ∈ T
    · rw [hMA j k, if_neg]
      · ring
      · intro h; apply hv; rw [h v (hTS v hvT)]; simp [hj2, hvT]
    · rw [hMB i j, if_neg]
      · ring
      · intro h; apply hv; rw [← h v hvT]; simp [hj2, hvT]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    obtain ⟨v, hv⟩ : ∃ v, j v ≠ j1 v := by
      by_contra h; push Not at h; exact hj (funext h)
    by_cases hvS : v ∈ S
    · rw [hMB j k, if_neg]
      · ring
      · intro h; apply hv
        rw [h v (fun hT => hTS v hT hvS)]; simp [hj1, hvS]
    · rw [hMA i j, if_neg]
      · ring
      · intro h; apply hv; rw [← h v hvS]; simp [hj1, hvS]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem onQubit_supp (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) : IsSupportedOn {q} (onQubit q M) := by
  refine ⟨fun a b => M (a ⟨q, Finset.mem_singleton_self q⟩) (b ⟨q, Finset.mem_singleton_self q⟩), ?_⟩
  intro i j
  rw [onQubit_apply]
  by_cases h : ∀ v, v ≠ q → i v = j v
  · rw [if_pos h, if_pos (fun v hv => h v (by simpa using hv))]; ring
  · rw [if_neg h, if_neg (fun h' => h (fun v hv => h' v (by simpa using hv)))]; ring

theorem onPair_supp (q₁ q₂ : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    IsSupportedOn {q₁, q₂} (onPair q₁ q₂ U) := by
  refine ⟨fun a b => U (a ⟨q₁, by simp⟩, a ⟨q₂, by simp⟩) (b ⟨q₁, by simp⟩, b ⟨q₂, by simp⟩), ?_⟩
  intro i j
  simp only [onPair, Matrix.of_apply]
  have : ∏ v, (if v = q₁ ∨ v = q₂ then (1 : ℂ) else if i v = j v then 1 else 0) =
      if (∀ v, v ∉ ({q₁, q₂} : Finset V) → i v = j v) then 1 else 0 := by
    have e : ∀ v, (if v = q₁ ∨ v = q₂ then (1 : ℂ) else if i v = j v then 1 else 0) =
        if (v = q₁ ∨ v = q₂ ∨ i v = j v) then 1 else 0 := by
      intro v; by_cases h1 : v = q₁ ∨ v = q₂
      · rw [if_pos h1, if_pos (by tauto)]
      · rw [if_neg h1]; by_cases h2 : i v = j v
        · rw [if_pos h2, if_pos (Or.inr (Or.inr h2))]
        · rw [if_neg h2, if_neg (by tauto)]
    rw [Finset.prod_congr rfl fun v _ => e v, Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rcases h v (Finset.mem_univ v) with h' | h' | h'
      · exact absurd h' hv.1
      · exact absurd h' hv.2
      · exact h'
    · intro h v _
      by_cases h1 : v = q₁
      · exact Or.inl h1
      · by_cases h2 : v = q₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (h v (by simp [h1, h2])))
  rw [this]
  split_ifs <;> ring

theorem one_eq_onQubit (q : V) : (1 : Op V) = onQubit q 1 := by
  unfold onQubit
  have : Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q 1 = fun _ => 1 := by
    funext v; by_cases h : v = q
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [this]
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨v, hv⟩ : ∃ v, i v ≠ j v := by
      by_contra h'; push Not at h'; exact h (funext h')
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [if_neg hv]

theorem kraus_supp (g : Gate V) (hg : GateOK g) (x : Record) (y : V → Fin 2) :
    IsSupportedOn g.support (Gate.kraus x y g) := by
  cases g with
  | idle q => simp only [Gate.kraus, Gate.support]; rw [one_eq_onQubit q]; exact onQubit_supp q 1
  | prep q => exact onQubit_supp q _
  | meas q l => exact onQubit_supp q _
  | u1 q U => exact onQubit_supp q _
  | u2 q₁ q₂ U => exact onPair_supp q₁ q₂ U
  | ctrl S U => exact (hg x).2.1

theorem gate_comm (g g' : Gate V) (hg : GateOK g) (hg' : GateOK g')
    (hd : Disjoint g.support g'.support) (x : Record) (y y' : V → Fin 2) :
    Commute (Gate.kraus x y g) (Gate.kraus x y' g') :=
  supp_comm (kraus_supp g hg x y) (kraus_supp g' hg' x y') hd

theorem unitaryPart_eq (g : Gate V) (hg : g.IsUnitaryGate) (x : Record) (y : V → Fin 2) :
    Gate.unitaryPart x g = Gate.kraus x y g := by
  cases g with
  | idle q => rfl
  | prep q => simp [Gate.IsUnitaryGate] at hg
  | meas q l => simp [Gate.IsUnitaryGate] at hg
  | u1 q U => rfl
  | u2 q₁ q₂ U => rfl
  | ctrl S U => rfl

theorem empty_scalar (g : Gate V) (hg : GateOK g) (he : g.support = ∅) (x : Record) (y : V → Fin 2) :
    ∃ c, UM c ∧ Gate.kraus x y g = c • 1 := by
  cases g with
  | idle q => simp [Gate.support] at he
  | prep q => simp [Gate.support] at he
  | meas q l => simp [Gate.support] at he
  | u1 q U => simp [Gate.support] at he
  | u2 q₁ q₂ U => simp [Gate.support] at he
  | ctrl S U =>
    simp only [Gate.support] at he
    subst he
    obtain ⟨hU, ⟨B, hB⟩, _⟩ := hg x
    have e0 : ∀ a b : (↥(∅ : Finset V)) → Fin 2, B a b = B (fun v => (Finset.notMem_empty _ v.2).elim)
        (fun v => (Finset.notMem_empty _ v.2).elim) := by
      intro a b
      congr 1 <;> funext v <;> exact (Finset.notMem_empty _ v.2).elim
    set c := B (fun v => (Finset.notMem_empty _ v.2).elim) (fun v => (Finset.notMem_empty _ v.2).elim) with hc
    have hUx : U x = c • 1 := by
      ext i j
      rw [hB, e0, Matrix.smul_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg, if_neg h]
        · simp
        · intro h'; exact h (funext fun v => h' v (by simp))
    refine ⟨c, ?_, hUx⟩
    have hu := hU
    rw [hUx, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu
    have := congrFun (congrFun hu 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    unfold UM
    rw [mul_comm]
    simpa [Matrix.smul_apply, Matrix.one_apply, Finset.sum_ite_eq'] using this

/-! ## Products of commuting factors -/

theorem prod_split_comm {α M : Type*} [Monoid M] (l : List α) (f : α → M) (p : α → Bool)
    (hc : l.Pairwise (fun a b => Commute (f a) (f b))) :
    (l.map f).prod = ((l.filter p).map f).prod * ((l.filter (fun a => !p a)).map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hc
    rw [List.map_cons, List.prod_cons, ih hc.2]
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [ha])]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · rw [List.filter_cons_of_neg ha, List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.prod_cons]
      have hcomm : Commute (f a) ((l.filter p).map f).prod := by
        apply Commute.list_prod_right
        intro b hb
        rw [List.mem_map] at hb
        obtain ⟨b', hb', rfl⟩ := hb
        exact hc.1 b' (List.mem_of_mem_filter hb')
      rw [← mul_assoc, hcomm.eq, mul_assoc]

theorem prod_filter_one {α M : Type*} [Monoid M] (l : List α) (f : α → M) (p : α → Bool)
    (h : ∀ a ∈ l, p a = false → f a = 1) : ((l.filter p).map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha]; simp only [List.map_cons, List.prod_cons, ih']
    · rw [List.filter_cons_of_neg ha]
      simp only [List.map_cons, List.prod_cons, ih', h a (List.mem_cons_self ..) (by simpa using ha),
        one_mul]

theorem prod_mul_prod_comm {α M : Type*} [Monoid M] (l : List α) (a b : α → M) (hnd : l.Nodup)
    (hc : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Commute (a i) (b j)) :
    (l.map a).prod * (l.map b).prod = (l.map fun i => a i * b i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    have hA : Commute (l.map a).prod (b i) := by
      apply Commute.list_prod_left
      intro c hc'
      rw [List.mem_map] at hc'
      obtain ⟨j, hj, rfl⟩ := hc'
      exact hc j (List.mem_cons_of_mem _ hj) i (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hj))
    rw [← ih hnd.2 (fun i' hi' j' hj' hne => hc i' (List.mem_cons_of_mem _ hi') j'
      (List.mem_cons_of_mem _ hj') hne)]
    calc a i * (l.map a).prod * (b i * (l.map b).prod)
        = a i * ((l.map a).prod * b i) * (l.map b).prod := by simp only [mul_assoc]
      _ = a i * (b i * (l.map a).prod) * (l.map b).prod := by rw [hA.eq]
      _ = _ := by simp only [mul_assoc]

theorem scalar_prod (l : List (Op V)) (h : ∀ A ∈ l, ∃ c, UM c ∧ A = c • 1) :
    ∃ c, UM c ∧ l.prod = c • 1 := by
  induction l with
  | nil => exact ⟨1, UM_one, by simp⟩
  | cons A l ih =>
    obtain ⟨c, hc, hA⟩ := h A (List.mem_cons_self ..)
    obtain ⟨c', hc', hl⟩ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    refine ⟨c * c', hc.mul hc', ?_⟩
    rw [List.prod_cons, hA, hl, smul_mul_smul_comm, Matrix.one_mul]

theorem layer_pairwise (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    (hok : ∀ g ∈ L, GateOK g) (x : Record) (y : V → Fin 2) :
    L.Pairwise (fun a b => Commute (Gate.kraus x y a) (Gate.kraus x y b)) := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have := (List.pairwise_iff_forall_sublist.mp hL) hab
  exact gate_comm a b (hok a (hab.subset (by simp))) (hok b (hab.subset (by simp))) this x y y

theorem pairwise_filter' {α : Type*} {R : α → α → Prop} (l : List α) (p : α → Bool)
    (h : l.Pairwise R) : (l.filter p).Pairwise R := h.filter p

/-! ## Splitting a layer along disjoint regions -/

section split

variable {ι : Type*} (Ωf : ι → Finset V)

def inS (i : ι) (g : Gate V) : Bool := decide (g.support ⊆ Ωf i ∧ g.support.Nonempty)

open Classical in
noncomputable def outS (J : List ι) (g : Gate V) : Bool := decide (∀ i ∈ J, Disjoint g.support (Ωf i))

theorem layer_regions (J : List ι) (hJ : J.Nodup)
    (hJd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Ωf i) (Ωf j)) (x : Record) (y : V → Fin 2) :
    ∀ (L : List (Gate V)), L.Pairwise (fun g h => Disjoint g.support h.support) →
      (∀ g ∈ L, GateOK g) → (∀ i ∈ J, ∀ g ∈ L, g.support ⊆ Ωf i ∨ Disjoint g.support (Ωf i)) →
      (L.map (Gate.kraus x y)).prod =
        (J.map fun i => ((L.filter (inS Ωf i)).map (Gate.kraus x y)).prod).prod *
          ((L.filter (outS Ωf J)).map (Gate.kraus x y)).prod := by
  induction J with
  | nil =>
    intro L _ _ _
    have : L.filter (outS Ωf []) = L := by
      rw [List.filter_eq_self]; intro g _; simp [outS]
    simp [this]
  | cons i J ih =>
    intro L hL hok hval
    rw [List.nodup_cons] at hJ
    rw [prod_split_comm L _ (inS Ωf i) (layer_pairwise L hL hok x y)]
    have hL' := hL.filter (fun a => !inS Ωf i a)
    rw [ih hJ.2 (fun a ha b hb hab => hJd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)
      _ hL' (fun g hg => hok g (List.mem_of_mem_filter hg))
      (fun j hj g hg => hval j (List.mem_cons_of_mem _ hj) g (List.mem_of_mem_filter hg))]
    rw [List.map_cons, List.prod_cons, mul_assoc]
    congr 2
    · congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.filter_filter]
      congr 2
      apply List.filter_congr
      intro g hg
      have hij : i ≠ j := fun h => hJ.1 (h ▸ hj)
      have hd := hJd i (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj) hij
      simp only [inS, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases h : g.support ⊆ Ωf j ∧ g.support.Nonempty
      · have hni : ¬ (g.support ⊆ Ωf i) := by
          intro hsub
          obtain ⟨v, hv⟩ := h.2
          exact Finset.disjoint_left.mp hd (hsub hv) (h.1 hv)
        simp [h, hni]
      · simp [h]
    · rw [List.filter_filter]
      apply congrArg
      apply congrArg
      apply List.filter_congr
      intro g hg
      have hv := hval i (List.mem_cons_self ..) g hg
      simp only [inS, outS, List.mem_cons, forall_eq_or_imp]
      by_cases hd : Disjoint g.support (Ωf i)
      · have : ¬ (g.support ⊆ Ωf i ∧ g.support.Nonempty) := by
          rintro ⟨hsub, ⟨v, hv'⟩⟩
          exact Finset.disjoint_left.mp hd hv' (hsub hv')
        simp [this, hd]
      · have hsub : g.support ⊆ Ωf i := hv.resolve_right hd
        have hne : g.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he; apply hd; rw [he]; exact Finset.disjoint_empty_left _
        simp [hsub, hne, hd]

end split

/-! ## The region factor of a layer, and the outside factor -/

theorem region_factor (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    (hok : ∀ g ∈ L, GateOK g) (Ω₀ : Finset V) (hu : ∀ g ∈ L, g.support ⊆ Ω₀ → g.IsUnitaryGate)
    (x : Record) (y : V → Fin 2) :
    ∃ c, UM c ∧ ((L.filter fun g => decide (g.support ⊆ Ω₀)).map (Gate.unitaryPart x)).prod =
      c • ((L.filter (inS (fun _ : Unit => Ω₀) ())).map (Gate.kraus x y)).prod := by
  set L₀ := L.filter fun g => decide (g.support ⊆ Ω₀) with hL₀
  have e1 : L₀.map (Gate.unitaryPart x) = L₀.map (Gate.kraus x y) := by
    apply List.map_congr_left
    intro g hg
    rw [hL₀, List.mem_filter] at hg
    exact unitaryPart_eq g (hu g hg.1 (by simpa using hg.2)) x y
  have hpw : L₀.Pairwise (fun a b => Commute (Gate.kraus x y a) (Gate.kraus x y b)) :=
    (layer_pairwise L hL hok x y).filter _
  rw [e1, prod_split_comm L₀ _ (fun g => decide g.support.Nonempty) hpw]
  obtain ⟨c, hc, hsc⟩ := scalar_prod ((L₀.filter fun g : Gate V => !decide g.support.Nonempty).map
    (Gate.kraus x y)) (by
      intro A hA
      rw [List.mem_map] at hA
      obtain ⟨g, hg, rfl⟩ := hA
      rw [List.mem_filter] at hg
      have hg0 := List.mem_of_mem_filter hg.1
      have he : g.support = ∅ := by
        have := hg.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact Finset.not_nonempty_iff_eq_empty.mp this
      exact empty_scalar g (hok g hg0) he x y)
  refine ⟨c, hc, ?_⟩
  rw [hsc, Matrix.mul_smul, Matrix.mul_one]
  congr 2
  rw [hL₀, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro g _
  simp [inS, Bool.and_comm]

theorem find_unique (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    (g : Gate V) (hg : g ∈ L) (v : V) (hv : v ∈ g.support) :
    L.find? (fun h => decide (v ∈ h.support)) = some g := by
  induction L with
  | nil => simp at hg
  | cons h L ih =>
    rw [List.pairwise_cons] at hL
    by_cases hh : v ∈ h.support
    · rw [List.find?_cons]
      simp only [hh, decide_true]
      rcases List.mem_cons.mp hg with h1 | h1
      · rw [h1]
      · exact absurd (Finset.disjoint_left.mp (hL.1 g h1) hh hv) id
    · rw [List.find?_cons]
      simp only [hh, decide_false]
      rcases List.mem_cons.mp hg with h1 | h1
      · subst h1; exact absurd hv hh
      · exact ih hL.2 h1

theorem nodup_of_ne (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    (hne : ∀ g ∈ L, g.support.Nonempty) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons h L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.nodup_cons]
    refine ⟨fun hh => ?_, ih hL.2 (fun g hg => hne g (List.mem_cons_of_mem _ hg))⟩
    have := hL.1 h hh
    obtain ⟨v, hv⟩ := hne h (List.mem_cons_self ..)
    exact Finset.disjoint_left.mp this hv hv

/-- the products of the gates selected by `p` agree up to a phase when the two layers have the
same nonempty selected gates -/
theorem select_eq (L L' : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    (hL' : L'.Pairwise (fun g h => Disjoint g.support h.support))
    (hok : ∀ g ∈ L, GateOK g) (hok' : ∀ g ∈ L', GateOK g) (p : Gate V → Bool)
    (h1 : ∀ g ∈ L, p g = true → g.support.Nonempty → g ∈ L')
    (h2 : ∀ g ∈ L', p g = true → g.support.Nonempty → g ∈ L) (x : Record) (y : V → Fin 2) :
    ∃ c, UM c ∧ ((L.filter p).map (Gate.kraus x y)).prod =
      c • ((L'.filter p).map (Gate.kraus x y)).prod := by
  have hsplit : ∀ (M : List (Gate V)), M.Pairwise (fun g h => Disjoint g.support h.support) →
      (∀ g ∈ M, GateOK g) → ∃ c, UM c ∧ ((M.filter p).map (Gate.kraus x y)).prod =
        c • (((M.filter p).filter fun g => decide g.support.Nonempty).map (Gate.kraus x y)).prod := by
    intro M hM hokM
    have hpw := (layer_pairwise M hM hokM x y).filter p
    rw [prod_split_comm _ _ (fun g => decide g.support.Nonempty) hpw]
    obtain ⟨c, hc, hsc⟩ := scalar_prod (((M.filter p).filter fun g : Gate V =>
      !decide g.support.Nonempty).map (Gate.kraus x y)) (by
        intro A hA
        rw [List.mem_map] at hA
        obtain ⟨g, hg, rfl⟩ := hA
        rw [List.mem_filter] at hg
        have hg0 := List.mem_of_mem_filter hg.1
        have he : g.support = ∅ := by
          have := hg.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
          exact Finset.not_nonempty_iff_eq_empty.mp this
        exact empty_scalar g (hokM g hg0) he x y)
    refine ⟨c, hc, ?_⟩
    rw [hsc, Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨c1, hc1, e1⟩ := hsplit L hL hok
  obtain ⟨c2, hc2, e2⟩ := hsplit L' hL' hok'
  have hperm : ((L.filter p).filter fun g => decide g.support.Nonempty).Perm
      ((L'.filter p).filter fun g => decide g.support.Nonempty) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro g
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hg, hp⟩, hn⟩; exact ⟨⟨h1 g hg hp hn, hp⟩, hn⟩
      · rintro ⟨⟨hg, hp⟩, hn⟩; exact ⟨⟨h2 g hg hp hn, hp⟩, hn⟩
    · exact nodup_of_ne _ ((hL.filter p).filter _) (fun g hg => by
        rw [List.mem_filter] at hg; simpa using hg.2)
    · exact nodup_of_ne _ ((hL'.filter p).filter _) (fun g hg => by
        rw [List.mem_filter] at hg; simpa using hg.2)
  have hpw : (((L.filter p).filter fun g => decide g.support.Nonempty).map (Gate.kraus x y)).Pairwise
      Commute := by
    rw [List.pairwise_map]
    exact ((layer_pairwise L hL hok x y).filter p).filter _
  have heq := (hperm.map (Gate.kraus x y)).prod_eq' hpw
  refine ⟨c1 * c2⁻¹, hc1.mul (UM.inv hc2), ?_⟩
  rw [e1, e2, heq, smul_smul]
  have : c2 ≠ 0 := by
    intro h0; unfold UM at hc2; rw [h0] at hc2; simp at hc2
  rw [mul_assoc, inv_mul_cancel₀ this, mul_one]

/-- unitaries with the same conjugation action agree up to a phase -/
theorem prop_of_conj {U W : Op V} (hU : U ∈ Matrix.unitaryGroup (V → Fin 2) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (V → Fin 2) ℂ) (h : ∀ ρ, conj U ρ = conj W ρ) :
    ∃ d, UM d ∧ U = d • W := by
  have hU1 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU; rwa [Matrix.star_eq_conjTranspose] at this
  have hW1 : Wᴴ * W = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hW; rwa [Matrix.star_eq_conjTranspose] at this
  have hW2 : W * Wᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hW; rwa [Matrix.star_eq_conjTranspose] at this
  set M := Wᴴ * U with hMdef
  have hMu : Mᴴ * M = 1 := by
    rw [hMdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * W * (Wᴴ * U) = Uᴴ * (W * Wᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW2, Matrix.mul_one, hU1]
  have hM : ∀ ρ, M * ρ * Mᴴ = ρ := by
    intro ρ
    have := h ρ
    unfold conj at this
    rw [hMdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Wᴴ * U * ρ * (Uᴴ * W) = Wᴴ * (U * ρ * Uᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (W * ρ * Wᴴ) * W := by rw [this]
      _ = (Wᴴ * W) * ρ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
  have hcomm : ∀ ρ, M * ρ = ρ * M := by
    intro ρ
    calc M * ρ = M * ρ * (Mᴴ * M) := by rw [hMu, Matrix.mul_one]
      _ = (M * ρ * Mᴴ) * M := by simp only [Matrix.mul_assoc]
      _ = ρ * M := by rw [hM]
  obtain ⟨d, hd⟩ := Matrix.mem_range_scalar_of_commute_single (M := M)
    (fun i j _ => (hcomm _).symm)
  have hMd : M = d • 1 := by rw [← hd]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  have hUWM : U = W * M := by rw [hMdef, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
  refine ⟨d, ?_, by rw [hUWM, hMd, Matrix.mul_smul, Matrix.mul_one]⟩
  rw [hMd] at hMu
  have := congrFun (congrFun hMu 0) 0
  simp [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] at this
  unfold UM
  simpa [Matrix.smul_apply, Matrix.one_apply, Finset.sum_ite_eq'] using this

/-! ## The region products along the layers -/

section regions

variable {m : ℕ} (R : Fin m → Rect V)

def Jn (n : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun j => decide ((R j).t ≤ n ∧ n < (R j).t + (R j).Δ)

def Jact (n : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun j => decide ((R j).t < n ∧ n < (R j).t + (R j).Δ)

def Jclose (n : ℕ) : List (Fin m) :=
  (Jn R n).filter fun j => !decide (n + 1 < (R j).t + (R j).Δ)

def Ωf : Fin m → Finset V := fun j => (R j).Ω

variable (C : Circuit V)

noncomputable def Afac (j : Fin m) (s : ℕ) (x : Record) : Op V :=
  (((C.layerAt s).filter fun g => decide (g.support ⊆ (R j).Ω)).map (Gate.unitaryPart x)).prod

noncomputable def Wop (j : Fin m) (n : ℕ) (x : Record) : Op V :=
  ((List.range (n - (R j).t)).map fun i => Afac R C j ((R j).t + i) x).reverse.prod

noncomputable def Oprod (n : ℕ) (x : Record) (y : V → Fin 2) : Op V :=
  (((C.layerAt n).filter (outS (Ωf R) (Jn R n))).map (Gate.kraus x y)).prod

theorem Wop_succ (j : Fin m) (n : ℕ) (x : Record) (h : (R j).t ≤ n) :
    Wop R C j (n + 1) x = Afac R C j n x * Wop R C j n x := by
  unfold Wop
  rw [show n + 1 - (R j).t = (n - (R j).t) + 1 by omega, List.range_succ, List.map_append,
    List.reverse_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons]
  rw [show (R j).t + (n - (R j).t) = n by omega]
  simp

theorem Wop_le (j : Fin m) (n : ℕ) (x : Record) (h : n ≤ (R j).t) : Wop R C j n x = 1 := by
  unfold Wop; rw [show n - (R j).t = 0 by omega]; simp

theorem Wop_end (j : Fin m) (x : Record) :
    Wop R C j ((R j).t + (R j).Δ) x = regionOp C (R j) x := by
  unfold Wop regionOp Afac; rw [show (R j).t + (R j).Δ - (R j).t = (R j).Δ by omega]

theorem Jn_nodup (n : ℕ) : (Jn R n).Nodup := (List.nodup_finRange m).filter _

theorem mem_Jn {n : ℕ} {j : Fin m} : j ∈ Jn R n ↔ (R j).t ≤ n ∧ n < (R j).t + (R j).Δ := by
  simp [Jn]

theorem mem_Jact {n : ℕ} {j : Fin m} : j ∈ Jact R n ↔ (R j).t < n ∧ n < (R j).t + (R j).Δ := by
  simp [Jact]

theorem Jact_eq (n : ℕ) : Jact R n = (Jn R n).filter fun j => decide ((R j).t < n) := by
  unfold Jact Jn
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  simp only [Bool.decide_and, Bool.and_comm]
  by_cases h1 : (R j).t < n
  · simp [h1, le_of_lt h1]
  · simp [h1]

theorem Jact_succ (n : ℕ) :
    Jact R (n + 1) = (Jn R n).filter fun j => decide (n + 1 < (R j).t + (R j).Δ) := by
  unfold Jact Jn
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  by_cases h1 : (R j).t < n + 1 <;> by_cases h2 : n + 1 < (R j).t + (R j).Δ <;> simp [h1, h2] <;> omega

end regions

theorem prod_smul_ex {ι : Type*} (l : List ι) (f g : ι → Op V)
    (h : ∀ j ∈ l, ∃ c, UM c ∧ f j = c • g j) : ∃ c, UM c ∧ (l.map f).prod = c • (l.map g).prod := by
  induction l with
  | nil => exact ⟨1, UM_one, by simp⟩
  | cons j l ih =>
    obtain ⟨c, hc, hj⟩ := h j (List.mem_cons_self ..)
    obtain ⟨c', hc', hl⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨c * c', hc.mul hc', ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [hj, hl, smul_mul_smul_comm]

section generic

variable {m : ℕ} (R : Fin m → Rect V) (G : Circuit V) (hG : G.IsCliffordCircuit)
  (hRG : ∀ j, (R j).IsUnitaryFor G) (hdisj : PairwiseDisjointRects R)

include hG hRG in
theorem region_gate (j : Fin m) (s : ℕ) (h1 : (R j).t ≤ s) (h2 : s < (R j).t + (R j).Δ)
    (g : Gate V) (hg : g ∈ G.layerAt s) (hsub : g.support ⊆ (R j).Ω) :
    g.IsUnitaryGate ∧ GateOK g :=
  ⟨(hRG j).2 s h1 h2 g hg hsub, (Alt.layerOK_of G hG s (by have := (hRG j).1.2.1; omega)).2.2 g hg⟩

include hG hRG in
theorem comm_Afac (B : Op V) (j : Fin m) (s : ℕ) (h1 : (R j).t ≤ s) (h2 : s < (R j).t + (R j).Δ)
    (x : Record) (hB : ∀ g ∈ G.layerAt s, g.support ⊆ (R j).Ω → Commute B (Gate.kraus x (fun _ => 0) g)) :
    Commute B (Afac R G j s x) := by
  unfold Afac
  apply Commute.list_prod_right
  intro A hA
  rw [List.mem_map] at hA
  obtain ⟨g, hg, rfl⟩ := hA
  rw [List.mem_filter] at hg
  have hsub : g.support ⊆ (R j).Ω := by simpa using hg.2
  rw [unitaryPart_eq g (region_gate R G hG hRG j s h1 h2 g hg.1 hsub).1 x (fun _ => 0)]
  exact hB g hg.1 hsub

include hG hRG in
theorem comm_Wop (B : Op V) (j : Fin m) (n : ℕ) (hn : n ≤ (R j).t + (R j).Δ) (x : Record)
    (hB : ∀ s, (R j).t ≤ s → s < n → ∀ g ∈ G.layerAt s, g.support ⊆ (R j).Ω →
      Commute B (Gate.kraus x (fun _ => 0) g)) :
    Commute B (Wop R G j n x) := by
  unfold Wop
  apply Commute.list_prod_right
  intro A hA
  rw [List.mem_reverse, List.mem_map] at hA
  obtain ⟨i, hi, rfl⟩ := hA
  rw [List.mem_range] at hi
  exact comm_Afac R G hG hRG B j _ (by omega) (by omega) x (hB _ (by omega) (by omega))

include hdisj in
theorem Jn_disj (n : ℕ) (j j' : Fin m) (hj : j ∈ Jn R n) (hj' : j' ∈ Jn R n) (hne : j ≠ j') :
    Disjoint (R j).Ω (R j').Ω := by
  rw [mem_Jn] at hj hj'
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact hdisj j j' hne n v ⟨⟨by omega, by omega, hv⟩, ⟨by omega, by omega, hv'⟩⟩

include hG hRG hdisj in
theorem layer_decomp (n : ℕ) (hn : n < G.depth) (x : Record) (y : V → Fin 2) :
    ∃ c, UM c ∧ layerKraus (G.layerAt n) x y =
      c • (((Jn R n).map fun j => Afac R G j n x).prod * Oprod R G n x y) := by
  have hok := Alt.layerOK_of G hG n hn
  have hreg := layer_regions (Ωf R) (Jn R n) (Jn_nodup R n)
    (fun i hi j hj hij => Jn_disj R hdisj n i j hi hj hij) x y (G.layerAt n) hok.1 hok.2.2
    (fun i hi g hg => (hRG i).1.2.2 n (mem_Jn R |>.mp hi).1 (mem_Jn R |>.mp hi).2 g hg)
  obtain ⟨c, hc, hprod⟩ := prod_smul_ex (Jn R n)
    (fun i => (((G.layerAt n).filter (inS (Ωf R) i)).map (Gate.kraus x y)).prod)
    (fun j => Afac R G j n x) (by
      intro j hj
      obtain ⟨c, hc, h⟩ := region_factor (G.layerAt n) hok.1 hok.2.2 (R j).Ω
        (fun g hg hsub => (hRG j).2 n (mem_Jn R |>.mp hj).1 (mem_Jn R |>.mp hj).2 g hg hsub) x y
      refine ⟨c⁻¹, UM.inv hc, ?_⟩
      have hc0 : c ≠ 0 := by
        intro h0; unfold UM at hc; rw [h0] at hc; simp at hc
      show (((G.layerAt n).filter (inS (fun _ : Unit => (R j).Ω) ())).map (Gate.kraus x y)).prod =
        c⁻¹ • Afac R G j n x
      unfold Afac
      rw [h, smul_smul, inv_mul_cancel₀ hc0, one_smul])
  refine ⟨c, hc, ?_⟩
  unfold layerKraus Oprod
  rw [hreg, hprod, Matrix.smul_mul]

include hG hRG hdisj in
theorem step_G (f : ℕ → V → Pauli) (hint : ∀ j s v, (R j).InInterior s v → f s v = Pauli.I)
    (x : Record) (yy : ℕ → V → Fin 2) (n : ℕ) (hn : n < G.depth) (c₀ : ℂ) (E : Op V) (hc₀ : UM c₀)
    (hK : Kp G f x yy n = c₀ • (((Jact R n).map fun j => Wop R G j n x).prod * E)) :
    ∃ c, UM c ∧ Kp G f x yy (n + 1) = c • (((Jact R (n + 1)).map fun j => Wop R G j (n + 1) x).prod *
      (pauliOp (f n) * ((Jclose R n).map fun j => regionOp G (R j) x).prod *
        Oprod R G n x (yy n) * E)) := by
  have hok := Alt.layerOK_of G hG n hn
  obtain ⟨c₁, hc₁, hL⟩ := layer_decomp R G hG hRG hdisj n hn x (yy n)
  rw [Kp_succ, hL, hK]
  set A := ((Jn R n).map fun j => Afac R G j n x).prod with hA
  set O := Oprod R G n x (yy n) with hO
  set Wn := ((Jact R n).map fun j => Wop R G j n x).prod with hWndef
  set P := pauliOp (f n) with hP
  set W' := ((Jact R (n + 1)).map fun j => Wop R G j (n + 1) x).prod with hW'
  set Cl := ((Jclose R n).map fun j => regionOp G (R j) x).prod with hCl
  -- the outside gates commute with the open regions
  have hOW : O * Wn = Wn * O := by
    apply Commute.eq
    apply Commute.list_prod_right
    intro B hB
    rw [List.mem_map] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    have hj' := (mem_Jact R).mp hj
    apply comm_Wop R G hG hRG O j n (by omega) x
    intro s hs1 hs2 g hg hsub
    have hgok := (region_gate R G hG hRG j s hs1 (by omega) g hg hsub).2
    rw [hO]; unfold Oprod
    apply Commute.list_prod_left
    intro B hB
    rw [List.mem_map] at hB
    obtain ⟨h, hh, rfl⟩ := hB
    rw [List.mem_filter] at hh
    have hout := hh.2
    simp only [outS, decide_eq_true_eq] at hout
    have hdj := hout j ((mem_Jn R).mpr ⟨by omega, hj'.2⟩)
    exact gate_comm h g (hok.2.2 h hh.1) hgok (Finset.disjoint_of_subset_right hsub hdj) x _ _
  -- closed regions started at `n` contribute `1`
  have hWn : Wn = ((Jn R n).map fun j => Wop R G j n x).prod := by
    rw [hWndef, Jact_eq]
    apply prod_filter_one
    intro j hj hjf
    have hj' := (mem_Jn R).mp hj
    simp only [decide_eq_false_iff_not, not_lt] at hjf
    exact Wop_le R G j n x hjf
  have hAW : A * ((Jn R n).map fun j => Wop R G j n x).prod =
      ((Jn R n).map fun j => Wop R G j (n + 1) x).prod := by
    rw [hA, prod_mul_prod_comm _ _ _ (Jn_nodup R n)]
    · congr 1
      apply List.map_congr_left
      intro j hj
      rw [Wop_succ R G j n x ((mem_Jn R).mp hj).1]
    · intro j hj j' hj' hne
      have hd := Jn_disj R hdisj n j j' hj hj' hne
      apply comm_Wop R G hG hRG _ j' n (by have := (mem_Jn R).mp hj'; omega) x
      intro s hs1 hs2 g hg hsub
      have hgok := (region_gate R G hG hRG j' s hs1 (by have := (mem_Jn R).mp hj'; omega) g hg hsub).2
      apply Commute.symm
      apply comm_Afac R G hG hRG _ j n ((mem_Jn R).mp hj).1 ((mem_Jn R).mp hj).2 x
      intro g' hg' hsub'
      have hgok' := (region_gate R G hG hRG j n ((mem_Jn R).mp hj).1 ((mem_Jn R).mp hj).2 g' hg' hsub').2
      exact gate_comm g g' hgok hgok' (Finset.disjoint_of_subset_left hsub
        (Finset.disjoint_of_subset_right hsub' hd.symm)) x _ _
  have hsplit : ((Jn R n).map fun j => Wop R G j (n + 1) x).prod = W' * Cl := by
    rw [prod_split_comm (Jn R n) _ (fun j => decide (n + 1 < (R j).t + (R j).Δ))]
    · rw [hW', Jact_succ, hCl]
      congr 1
      unfold Jclose
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.mem_filter] at hj
      have h1 := (mem_Jn R).mp hj.1
      have h2 := hj.2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
      rw [show n + 1 = (R j).t + (R j).Δ by omega, Wop_end]
    · apply List.Nodup.pairwise_of_forall_ne (Jn_nodup R n)
      intro j hj j' hj' hne
      have hd := Jn_disj R hdisj n j j' hj hj' hne
      apply comm_Wop R G hG hRG _ j' (n + 1) (by have := (mem_Jn R).mp hj'; omega) x
      intro s hs1 hs2 g hg hsub
      have hgok := (region_gate R G hG hRG j' s hs1 (by have := (mem_Jn R).mp hj'; omega) g hg hsub).2
      apply Commute.symm
      apply comm_Wop R G hG hRG _ j (n + 1) (by have := (mem_Jn R).mp hj; omega) x
      intro s' hs1' hs2' g' hg' hsub'
      have hgok' := (region_gate R G hG hRG j s' hs1' (by have := (mem_Jn R).mp hj; omega) g' hg'
        hsub').2
      exact gate_comm g g' hgok hgok' (Finset.disjoint_of_subset_left hsub
        (Finset.disjoint_of_subset_right hsub' hd.symm)) x _ _
  have hPW : P * W' = W' * P := by
    apply Commute.eq
    apply Commute.list_prod_right
    intro B hB
    rw [List.mem_map] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    have hj' := (mem_Jact R).mp hj
    apply comm_Wop R G hG hRG P j (n + 1) (by omega) x
    intro s hs1 hs2 g hg hsub
    have hgok := (region_gate R G hG hRG j s hs1 (by omega) g hg hsub).2
    apply Commute.symm
    apply pauli_comm_gate g hgok (f n) _ x _
    intro v hv
    exact hint j n v ⟨by omega, by omega, hsub hv⟩
  refine ⟨c₁ * c₀, hc₁.mul hc₀, ?_⟩
  calc P * (c₁ • (A * O)) * (c₀ • (Wn * E))
      = (c₁ * c₀) • (P * A * (O * Wn) * E) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm c₀ c₁]
    _ = (c₁ * c₀) • (P * (A * Wn) * O * E) := by rw [hOW]; simp only [Matrix.mul_assoc]
    _ = (c₁ * c₀) • (P * W' * Cl * O * E) := by rw [hWn, hAW, hsplit]; simp only [Matrix.mul_assoc]
    _ = (c₁ * c₀) • (W' * (P * Cl * O * E)) := by rw [hPW]; simp only [Matrix.mul_assoc]

include hG hRG in
theorem regionOp_mem (j : Fin m) (x : Record) :
    regionOp G (R j) x ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  unfold regionOp
  apply Submonoid.list_prod_mem
  intro A hA
  rw [List.mem_reverse, List.mem_map] at hA
  obtain ⟨i, hi, rfl⟩ := hA
  rw [List.mem_range] at hi
  apply Submonoid.list_prod_mem
  intro B hB
  rw [List.mem_map] at hB
  obtain ⟨g, hg, rfl⟩ := hB
  rw [List.mem_filter] at hg
  have hsub : g.support ⊆ (R j).Ω := by simpa using hg.2
  have hug := region_gate R G hG hRG j _ (by omega) (by omega) g hg.1 hsub
  rw [unitaryPart_eq g hug.1 x (fun _ => 0)]
  exact Alt.bkraus_mem g hug.2 (bgate_of_unitary g hug.1) x _

end generic

section pair

variable {m : ℕ} (R : Fin m → Rect V) (C C' : Circuit V) (hC : C.IsCliffordCircuit)
  (hC' : C'.IsCliffordCircuit) (hD : C'.depth = C.depth) (hdisj : PairwiseDisjointRects R)
  (hRC : ∀ j, (R j).IsUnitaryFor C) (hRC' : ∀ j, (R j).IsUnitaryFor C')
  (hconj : ∀ j x ρ, conj (regionOp C (R j) x) ρ = conj (regionOp C' (R j) x) ρ)
  (hgate : ∀ s v, (∀ j, ¬ (R j).InOps s v) → C'.gateAt s v = C.gateAt s v)

include hD hC hC' hgate in
theorem O_prop (n : ℕ) (hn : n < C.depth) (x : Record) (y : V → Fin 2) :
    ∃ e, UM e ∧ Oprod R C n x y = e • Oprod R C' n x y := by
  have hok := Alt.layerOK_of C hC n hn
  have hok' := Alt.layerOK_of C' hC' n (by omega)
  have hnot : ∀ g : Gate V, outS (Ωf R) (Jn R n) g = true → ∀ v ∈ g.support,
      ∀ j, ¬ (R j).InOps n v := by
    intro g hg v hv j hj
    simp only [outS, decide_eq_true_eq] at hg
    have := hg j ((mem_Jn R).mpr ⟨hj.1, hj.2.1⟩)
    exact Finset.disjoint_left.mp this hv hj.2.2
  apply select_eq (C.layerAt n) (C'.layerAt n) hok.1 hok'.1 hok.2.2 hok'.2.2
  · intro g hg hp hne
    obtain ⟨v, hv⟩ := hne
    have h1 := hgate n v (hnot g hp v hv)
    unfold Circuit.gateAt at h1
    rw [find_unique _ hok.1 g hg v hv] at h1
    exact List.mem_of_find?_eq_some h1
  · intro g hg hp hne
    obtain ⟨v, hv⟩ := hne
    have h1 := hgate n v (hnot g hp v hv)
    unfold Circuit.gateAt at h1
    rw [find_unique _ hok'.1 g hg v hv] at h1
    exact List.mem_of_find?_eq_some h1.symm

include hD hC hC' hgate hdisj hRC hRC' hconj in
theorem kp_rel (f : ℕ → V → Pauli) (hint : ∀ j s v, (R j).InInterior s v → f s v = Pauli.I)
    (x : Record) (yy : ℕ → V → Fin 2) :
    ∀ n ≤ C.depth, ∃ c c' E, UM c ∧ UM c' ∧
      Kp C f x yy n = c • (((Jact R n).map fun j => Wop R C j n x).prod * E) ∧
      Kp C' f x yy n = c' • (((Jact R n).map fun j => Wop R C' j n x).prod * E) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨1, 1, 1, UM_one, UM_one, ?_, ?_⟩
    · have : Jact R 0 = [] := by
        unfold Jact; rw [List.filter_eq_nil_iff]; intro j _; simp
      rw [this]; simp [Kp]
    · have : Jact R 0 = [] := by
        unfold Jact; rw [List.filter_eq_nil_iff]; intro j _; simp
      rw [this]; simp [Kp]
  | succ n ih =>
    intro hn
    obtain ⟨c, c', E, hc, hc', h1, h2⟩ := ih (by omega)
    obtain ⟨c₂, hc₂, e1⟩ := step_G R C hC hRC hdisj f hint x yy n (by omega) c E hc h1
    obtain ⟨c₂', hc₂', e2⟩ := step_G R C' hC' hRC' hdisj f hint x yy n (by omega) c' E hc' h2
    obtain ⟨d, hd, hdeq⟩ := prod_smul_ex (Jclose R n) (fun j => regionOp C (R j) x)
      (fun j => regionOp C' (R j) x) (fun j _ => prop_of_conj (regionOp_mem R C hC hRC j x)
        (regionOp_mem R C' hC' hRC' j x) (hconj j x))
    obtain ⟨e, he, heeq⟩ := O_prop R C C' hC hC' hD hgate n (by omega) x (yy n)
    refine ⟨c₂ * (d * e), c₂', pauliOp (f n) * ((Jclose R n).map fun j => regionOp C' (R j) x).prod *
      Oprod R C' n x (yy n) * E, hc₂.mul (hd.mul he), hc₂', ?_, e2⟩
    rw [e1, hdeq, heeq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring

include hD hC hC' hgate hdisj hRC hRC' hconj in
theorem kp_final (f : ℕ → V → Pauli) (hint : ∀ j s v, (R j).InInterior s v → f s v = Pauli.I)
    (x : Record) (yy : ℕ → V → Fin 2) :
    ∃ c, UM c ∧ Kp C f x yy C.depth = c • Kp C' f x yy C.depth := by
  obtain ⟨c, c', E, hc, hc', h1, h2⟩ := kp_rel R C C' hC hC' hD hdisj hRC hRC' hconj hgate f hint x yy
    C.depth le_rfl
  have hJ : Jact R C.depth = [] := by
    unfold Jact; rw [List.filter_eq_nil_iff]
    intro j _
    have := (hRC j).1.2.1
    simp only [decide_eq_true_eq, not_and, not_lt]
    intro _; omega
  rw [hJ] at h1 h2
  simp only [List.map_nil, List.prod_nil, Matrix.one_mul] at h1 h2
  have hc0 : c' ≠ 0 := by
    intro h0; unfold UM at hc'; rw [h0] at hc'; simp at hc'
  refine ⟨c * c'⁻¹, hc.mul (UM.inv hc'), ?_⟩
  rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]

theorem mem_flatten_iff (G : Circuit V) (g : Gate V) :
    g ∈ G.layers.flatten ↔ ∃ s < G.depth, g ∈ G.layerAt s := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hg⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hL
    refine ⟨s, hs, ?_⟩
    unfold Circuit.layerAt; rw [List.getD_eq_getElem _ _ hs]; exact hg
  · rintro ⟨s, hs, hg⟩
    unfold Circuit.layerAt at hg; rw [List.getD_eq_getElem _ _ hs] at hg
    exact ⟨_, List.getElem_mem hs, hg⟩

include hD hC hC' hgate hRC in
theorem nonunit_mem (s : ℕ) (hs : s < C.depth) (g : Gate V) (hg : g ∈ C.layerAt s)
    (hng : ¬ g.IsUnitaryGate) : g ∈ C'.layerAt s := by
  have hok := Alt.layerOK_of C hC s hs
  obtain ⟨v, hv⟩ : g.support.Nonempty := by
    cases g with
    | prep q => exact ⟨q, by simp [Gate.support]⟩
    | meas q l => exact ⟨q, by simp [Gate.support]⟩
    | _ => exact absurd trivial hng
  have hnot : ∀ j, ¬ (R j).InOps s v := by
    intro j hj
    rcases (hRC j).1.2.2 s hj.1 hj.2.1 g hg with h | h
    · exact hng ((hRC j).2 s hj.1 hj.2.1 g hg h)
    · exact Finset.disjoint_left.mp h hv hj.2.2
  have h1 := hgate s v hnot
  unfold Circuit.gateAt at h1
  rw [find_unique _ hok.1 g hg v hv] at h1
  exact List.mem_of_find?_eq_some h1

include hD hC hC' hgate hRC' in
theorem nonunit_mem' (s : ℕ) (hs : s < C.depth) (g : Gate V) (hg : g ∈ C'.layerAt s)
    (hng : ¬ g.IsUnitaryGate) : g ∈ C.layerAt s := by
  have hok := Alt.layerOK_of C' hC' s (by omega)
  obtain ⟨v, hv⟩ : g.support.Nonempty := by
    cases g with
    | prep q => exact ⟨q, by simp [Gate.support]⟩
    | meas q l => exact ⟨q, by simp [Gate.support]⟩
    | _ => exact absurd trivial hng
  have hnot : ∀ j, ¬ (R j).InOps s v := by
    intro j hj
    rcases (hRC' j).1.2.2 s hj.1 hj.2.1 g hg with h | h
    · exact hng ((hRC' j).2 s hj.1 hj.2.1 g hg h)
    · exact Finset.disjoint_left.mp h hv hj.2.2
  have h1 := hgate s v hnot
  unfold Circuit.gateAt at h1
  rw [find_unique _ hok.1 g hg v hv] at h1
  exact List.mem_of_find?_eq_some h1.symm

include hD hC hC' hgate hRC hRC' in
theorem measLabels_eq : C.measLabels = C'.measLabels := by
  ext l
  simp only [Circuit.measLabels, Circuit.measLabelList, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, hl⟩
    obtain ⟨s, hs, hgs⟩ := (mem_flatten_iff C g).mp hg
    have hng : ¬ g.IsUnitaryGate := by
      cases g <;> simp_all [Gate.measLabel?, Gate.IsUnitaryGate]
    exact ⟨g, (mem_flatten_iff C' g).mpr ⟨s, by omega,
      nonunit_mem R C C' hC hC' hD hRC hgate s hs g hgs hng⟩, hl⟩
  · rintro ⟨g, hg, hl⟩
    obtain ⟨s, hs, hgs⟩ := (mem_flatten_iff C' g).mp hg
    have hng : ¬ g.IsUnitaryGate := by
      cases g <;> simp_all [Gate.measLabel?, Gate.IsUnitaryGate]
    exact ⟨g, (mem_flatten_iff C g).mpr ⟨s, by omega,
      nonunit_mem' R C C' hC hC' hD hRC' hgate s (by omega) g hgs hng⟩, hl⟩

include hD hC hC' hgate hRC hRC' in
theorem prep_iff (t : ℕ) (v : V) : C.IsPrepAt t v ↔ C'.IsPrepAt t v := by
  unfold Circuit.IsPrepAt
  by_cases ht : t < C.depth
  · constructor
    · intro h; exact nonunit_mem R C C' hC hC' hD hRC hgate t ht _ h (by simp [Gate.IsUnitaryGate])
    · intro h; exact nonunit_mem' R C C' hC hC' hD hRC' hgate t ht _ h (by simp [Gate.IsUnitaryGate])
  · have e1 : C.layerAt t = [] := by
      unfold Circuit.layerAt; rw [List.getD_eq_default]; unfold Circuit.depth at ht; omega
    have e2 : C'.layerAt t = [] := by
      unfold Circuit.layerAt; rw [List.getD_eq_default]; unfold Circuit.depth at hD ht; omega
    rw [e1, e2]

include hD hC hC' hgate hdisj hRC hRC' hconj in
theorem chan_eq (f : ℕ → V → Pauli) (hf : ∀ s, C.depth ≤ s → f s = fun _ => Pauli.I)
    (hint : ∀ j s v, (R j).InInterior s v → f s v = Pauli.I) :
    C.noisyChannel (toFault f : Fault C.depth V) = C'.noisyChannel (toFault f : Fault C'.depth V) := by
  have hML := measLabels_eq R C C' hC hC' hD hRC hRC' hgate
  let eL : C.measLabels ≃ C'.measLabels := Equiv.subtypeEquivRight (fun l => by rw [hML])
  let eX : (C.measLabels → Fin 2) ≃ (C'.measLabels → Fin 2) := Equiv.arrowCongr eL (Equiv.refl _)
  let eY : (Fin C.depth → V → Fin 2) ≃ (Fin C'.depth → V → Fin 2) :=
    Equiv.arrowCongr (finCongr hD.symm) (Equiv.refl _)
  have hext : ∀ x, C'.extLabels (eX x) = C.extLabels x := by
    intro x; funext l
    unfold Circuit.extLabels
    by_cases hl : l ∈ C.measLabels
    · have hl' : l ∈ C'.measLabels := hML ▸ hl
      rw [dif_pos hl, dif_pos hl']
      rfl
    · have hl' : l ∉ C'.measLabels := hML ▸ hl
      rw [dif_neg hl, dif_neg hl']
  have hy : ∀ y, InflK.extY (eY y) = InflK.extY y := by
    intro y; funext s
    unfold InflK.extY
    by_cases hs : s < C.depth
    · rw [dif_pos hs, dif_pos (by omega)]; rfl
    · rw [dif_neg hs, dif_neg (by omega)]
  have hfC : InflK.extF (toFault f : Fault C.depth V) = f := by
    funext s
    unfold InflK.extF toFault
    by_cases hs : s < C.depth
    · rw [dif_pos hs]
    · rw [dif_neg hs, hf s (by omega)]
  have hfC' : InflK.extF (toFault f : Fault C'.depth V) = f := by
    funext s
    unfold InflK.extF toFault
    by_cases hs : s < C'.depth
    · rw [dif_pos hs]
    · rw [dif_neg hs, hf s (by omega)]
  funext ρ
  unfold Circuit.noisyChannel Circuit.noisyBranch
  apply Fintype.sum_equiv eX
  intro x
  apply Fintype.sum_equiv eY
  intro y
  have hvalid : (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) ↔ (∀ t v, (eY y) t v ≠ 0 → C'.IsPrepAt t v) := by
    constructor
    · intro h t v hv
      have := h ((finCongr hD.symm).symm t) v hv
      rw [prep_iff R C C' hC hC' hD hRC hRC' hgate] at this
      exact this
    · intro h t v hv
      have := h (finCongr hD.symm t) v (by simpa [eY] using hv)
      rw [← prep_iff R C C' hC hC' hD hRC hRC' hgate] at this
      exact this
  by_cases hv : ∀ t v, y t v ≠ 0 → C.IsPrepAt t v
  · rw [if_pos hv, if_pos (hvalid.mp hv), noisyKraus_Kp, noisyKraus_Kp, hfC, hfC', hext, hy]
    obtain ⟨c, hc, hK⟩ := kp_final R C C' hC hC' hD hdisj hRC hRC' hconj hgate f hint (C.extLabels x)
      (InflK.extY y)
    rw [show C'.depth = C.depth from hD, hK, conj_UM hc]
  · rw [if_neg hv, if_neg (fun h => hv (hvalid.mpr h))]

end pair

theorem ls_transport {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D D' : ℕ} (h : D' = D)
    (F : Ω → Fault D' V) {q : ℝ} (hF : IsLocalStochastic μ F q) :
    IsLocalStochastic μ (fun ω => (toFault (InflK.extF (F ω)) : Fault D V)) q := by
  subst h
  have : (fun ω => (toFault (InflK.extF (F ω)) : Fault D' V)) = F := by
    funext ω s
    simp [toFault, InflK.extF, s.isLt]
  rw [this]; exact hF

theorem strength_bound (Δ Δ' : ℕ) (h1 : 1 ≤ Δ') (h2 : Δ' ≤ Δ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (Δ' : ℝ) ^ (1 / 2 : ℝ) * (2 * p ^ ((2 : ℝ) ^ (-((Δ' : ℝ) - 1)))) ^ (1 / (2 * (Δ' : ℝ))) ≤
      4 * ((Δ : ℝ) + 1) * p ^ ((2 : ℝ) ^ (-(Δ : ℝ)) / (2 * ((Δ : ℝ) + 1))) := by
  have hΔ' : (1 : ℝ) ≤ Δ' := by exact_mod_cast h1
  have hΔΔ : (Δ' : ℝ) ≤ Δ := by exact_mod_cast h2
  set e : ℝ := (2 : ℝ) ^ (-((Δ' : ℝ) - 1)) with he
  set a : ℝ := 1 / (2 * (Δ' : ℝ)) with ha
  set lam : ℝ := (2 : ℝ) ^ (-(Δ : ℝ)) / (2 * ((Δ : ℝ) + 1)) with hlam
  have he0 : 0 < e := by positivity
  have ha0 : 0 < a := by positivity
  have hlam0 : 0 < lam := by positivity
  have hpe : 0 ≤ p ^ e := Real.rpow_nonneg hp0 e
  rw [Real.mul_rpow (by norm_num) hpe, ← Real.rpow_mul hp0]
  have hA : (Δ' : ℝ) ^ (1 / 2 : ℝ) ≤ (Δ : ℝ) + 1 := by
    calc (Δ' : ℝ) ^ (1 / 2 : ℝ) ≤ (Δ' : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hΔ' (by norm_num)
      _ = Δ' := Real.rpow_one _
      _ ≤ Δ + 1 := by linarith
  have hB : (2 : ℝ) ^ a ≤ 2 := by
    calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [ha, div_le_one (by positivity)]; linarith
      _ = 2 := Real.rpow_one _
  have hC : p ^ (e * a) ≤ p ^ lam := by
    rcases eq_or_lt_of_le hp0 with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · apply Real.rpow_le_rpow_of_exponent_ge h0 hp1
      rw [hlam, he, ha, mul_one_div]
      calc (2 : ℝ) ^ (-(Δ : ℝ)) / (2 * ((Δ : ℝ) + 1))
          ≤ (2 : ℝ) ^ (-((Δ' : ℝ) - 1)) / (2 * ((Δ : ℝ) + 1)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            linarith
        _ ≤ (2 : ℝ) ^ (-((Δ' : ℝ) - 1)) / (2 * (Δ' : ℝ)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            linarith
  have hA0 : 0 ≤ (Δ' : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hB0 : 0 ≤ (2 : ℝ) ^ a := by positivity
  have hC0 : 0 ≤ p ^ (e * a) := Real.rpow_nonneg hp0 _
  calc 2 * (Δ' : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ a * p ^ (e * a))
      ≤ 2 * ((Δ : ℝ) + 1) * (2 * p ^ lam) := by
        apply mul_le_mul (by linarith) (mul_le_mul hB hC hC0 (by norm_num)) (by positivity)
          (by positivity)
    _ = 4 * ((Δ : ℝ) + 1) * p ^ lam := by ring

end Sub


namespace Ad

open Matrix CP L512 InflK Alt Cl Sub

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Single-qubit computations -/

theorem pauli_two (A B : V → Pauli) : ∃ c, UM c ∧ pauliOp A * pauliOp B = c • pauliOp (A + B) := by
  obtain ⟨c, hc, h⟩ := prodP_eq_of_sum [A, B] [A + B] (by simp)
  refine ⟨c, hc, ?_⟩
  simpa [prodP] using h

theorem onQubit_pauli (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) (A : V → Pauli) :
    onQubit q M * pauliOp A = tensorOp (Function.update (fun v => (A v).mat) q (M * (A q).mat)) := by
  unfold onQubit pauliOp
  rw [tensorOp_mul]
  congr 1
  funext v
  by_cases hv : v = q
  · subst hv; simp
  · simp [Function.update_of_ne hv]

theorem pauli_onQubit (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) (A : V → Pauli) :
    pauliOp A * onQubit q M = tensorOp (Function.update (fun v => (A v).mat) q ((A q).mat * M)) := by
  unfold onQubit pauliOp
  rw [tensorOp_mul]
  congr 1
  funext v
  by_cases hv : v = q
  · subst hv; simp
  · simp [Function.update_of_ne hv]

theorem tensorOp_update_smul (G : V → Matrix (Fin 2) (Fin 2) ℂ) (q : V) (c : ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp (Function.update G q (c • K)) = c • tensorOp (Function.update G q K) := by
  have : Function.update G q (c • K) = fun v => (if v = q then c else 1) • Function.update G q K v := by
    funext v
    by_cases hv : v = q
    · subst hv; simp
    · simp [Function.update_of_ne hv, hv]
  rw [this, tensorOp_smul]
  congr 1
  rw [Finset.prod_ite_eq' Finset.univ q (fun _ => c)]
  simp

theorem meas_mat (s : Fin 2) (P : Pauli) :
    ∃ c, UM c ∧ ketbra s s * P.mat = c • (Pauli.mat (P.1, 0) * ketbra (s + P.1) (s + P.1)) := by
  obtain ⟨a, b⟩ := P
  refine ⟨if b = 1 ∧ s + a = 1 then -1 else 1, by split_ifs <;> simp [UM], ?_⟩
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, ketbra, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail])

theorem prep_mat (y : Fin 2) (P : Pauli) :
    ∃ c, UM c ∧ ketbra 0 y * P.mat = c • ketbra 0 (y + P.1) := by
  obtain ⟨a, b⟩ := P
  refine ⟨if b = 1 ∧ y + a = 1 then -1 else 1, by split_ifs <;> simp [UM], ?_⟩
  fin_cases y <;> fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, ketbra, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail])

theorem meas_gate (q : V) (s : Fin 2) (A : V → Pauli) :
    ∃ c, UM c ∧ onQubit q (ketbra s s) * pauliOp A =
      c • (pauliOp (Function.update A q ((A q).1, 0)) *
        onQubit q (ketbra (s + (A q).1) (s + (A q).1))) := by
  obtain ⟨c, hc, h⟩ := meas_mat s (A q)
  refine ⟨c, hc, ?_⟩
  rw [onQubit_pauli, h, tensorOp_update_smul, pauli_onQubit]
  congr 2
  funext v
  by_cases hv : v = q
  · subst hv; simp
  · simp [Function.update_of_ne hv]

theorem prep_gate (q : V) (y : Fin 2) (A : V → Pauli) :
    ∃ c, UM c ∧ onQubit q (ketbra 0 y) * pauliOp A =
      c • (pauliOp (Function.update A q Pauli.I) * onQubit q (ketbra 0 (y + (A q).1))) := by
  obtain ⟨c, hc, h⟩ := prep_mat y (A q)
  refine ⟨c, hc, ?_⟩
  rw [onQubit_pauli, h, tensorOp_update_smul, pauli_onQubit]
  congr 2
  funext v
  by_cases hv : v = q
  · subst hv; simp [pmat_I]
  · simp [Function.update_of_ne hv]

/-! ## Gates of a partition layer -/

theorem unique_gate (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    {g g' : Gate V} (hg : g ∈ L) (hg' : g' ∈ L) {v : V} (hv : v ∈ g.support) (hv' : v ∈ g'.support) :
    g = g' := by
  have h1 := find_unique L hL g hg v hv
  have h2 := find_unique L hL g' hg' v hv'
  rw [h1] at h2
  exact Option.some_inj.mp h2

theorem filterMap_nodup_eq {α β : Type*} (L : List α) (f : α → Option β) (hL : (L.filterMap f).Nodup)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) {l : β} (hfa : f a = some l) (hfb : f b = some l) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    by_cases hc : f c = none
    · rw [List.filterMap_cons_none hc] at hL
      rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
      · rw [h1, h2]
      · subst h1; rw [hc] at hfa; simp at hfa
      · subst h2; rw [hc] at hfb; simp at hfb
      · exact ih hL h1 h2
    · obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp hc
      rw [List.filterMap_cons_some hl', List.nodup_cons] at hL
      rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
      · rw [h1, h2]
      · exfalso; subst h1; rw [hfa] at hl'; cases hl'
        exact hL.1 (List.mem_filterMap.mpr ⟨b, h2, hfb⟩)
      · exfalso; subst h2; rw [hfb] at hl'; cases hl'
        exact hL.1 (List.mem_filterMap.mpr ⟨a, h1, hfa⟩)
      · exact ih hL.2 h1 h2

theorem label_unique (C : Circuit V) (hC : C.IsCliffordCircuit) {s s' : ℕ} {q q' : V} {l : ℕ}
    (h1 : Gate.meas q l ∈ C.layerAt s) (h2 : Gate.meas q' l ∈ C.layerAt s') : s = s' ∧ q = q' := by
  have hnd := hC.1.2
  unfold Circuit.measLabelList at hnd
  rw [List.filterMap_flatten, List.nodup_flatten] at hnd
  have hs : s < C.depth := by
    by_contra hs
    unfold Circuit.layerAt at h1; rw [List.getD_eq_default _ _ (by unfold Circuit.depth at hs; omega)] at h1
    simp at h1
  have hs' : s' < C.depth := by
    by_contra hs'
    unfold Circuit.layerAt at h2; rw [List.getD_eq_default _ _ (by unfold Circuit.depth at hs'; omega)] at h2
    simp at h2
  unfold Circuit.layerAt at h1 h2
  rw [List.getD_eq_getElem _ _ hs] at h1
  rw [List.getD_eq_getElem _ _ hs'] at h2
  have hl1 : l ∈ C.layers[s].filterMap Gate.measLabel? :=
    List.mem_filterMap.mpr ⟨_, h1, rfl⟩
  have hl2 : l ∈ C.layers[s'].filterMap Gate.measLabel? :=
    List.mem_filterMap.mpr ⟨_, h2, rfl⟩
  have hss : s = s' := by
    by_contra hne
    have hpw := hnd.2
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hpw s s' (by simpa [Circuit.depth] using hs) (by simpa [Circuit.depth] using hs') hlt
      simp only [List.getElem_map] at this
      exact List.disjoint_left.mp this hl1 hl2
    · have := hpw s' s (by simpa [Circuit.depth] using hs') (by simpa [Circuit.depth] using hs) hlt
      simp only [List.getElem_map] at this
      exact List.disjoint_left.mp this hl2 hl1
  subst hss
  refine ⟨rfl, ?_⟩
  have hnd' := hnd.1 _ (List.mem_map.mpr ⟨C.layers[s], List.getElem_mem hs, rfl⟩)
  have := filterMap_nodup_eq _ Gate.measLabel? hnd' h1 h2 rfl rfl
  cases this; rfl

/-! ## Equality up to a phase -/

def Eqp (A B : Op V) : Prop := ∃ c : ℂ, UM c ∧ A = c • B

theorem Eqp.refl (A : Op V) : Eqp A A := ⟨1, UM_one, by simp⟩

theorem Eqp.of_eq {A B : Op V} (h : A = B) : Eqp A B := ⟨1, UM_one, by simp [h]⟩

theorem Eqp.trans {A B D : Op V} (h1 : Eqp A B) (h2 : Eqp B D) : Eqp A D := by
  obtain ⟨c, hc, e1⟩ := h1; obtain ⟨d, hd, e2⟩ := h2
  exact ⟨c * d, hc.mul hd, by rw [e1, e2, smul_smul]⟩

theorem Eqp.mul_left (M : Op V) {A B : Op V} (h : Eqp A B) : Eqp (M * A) (M * B) := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c, hc, by rw [e, Matrix.mul_smul]⟩

theorem Eqp.mul_right (M : Op V) {A B : Op V} (h : Eqp A B) : Eqp (A * M) (B * M) := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c, hc, by rw [e, Matrix.smul_mul]⟩

theorem Eqp.smul_left {c : ℂ} (hc : UM c) (A : Op V) : Eqp (c • A) A := ⟨c, hc, rfl⟩

theorem Eqp.symm {A B : Op V} (h : Eqp A B) : Eqp B A := by
  obtain ⟨c, hc, e⟩ := h
  have hc0 : c ≠ 0 := by intro h0; unfold UM at hc; rw [h0] at hc; simp at hc
  exact ⟨c⁻¹, UM.inv hc, by rw [e, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

theorem eqp_pauli (A B D : V → Pauli) (h : A + B = D) : Eqp (pauliOp A * pauliOp B) (pauliOp D) := by
  obtain ⟨c, hc, e⟩ := pauli_two A B; rw [h] at e; exact ⟨c, hc, e⟩

/-! ## One adaptive rectangle -/

section one

variable (R : AdaptiveRect V)

def eb (f : ℕ → V → Pauli) : V → Fin 2 :=
  fun q => if q ∈ R.Ω₁ ∧ 1 ≤ R.t then (f (R.t - 1) q).1 else 0

def xfl (f : ℕ → V → Pauli) (x : Record) : Record :=
  fun l => x l + ∑ q ∈ R.Ω₁, if R.lbl q = l then eb R f q else 0

noncomputable def A0 (f : ℕ → V → Pauli) : V → Pauli :=
  if 1 ≤ R.t then restr R.Ω (f (R.t - 1)) else 0

def postM (A : V → Pauli) : V → Pauli := fun v => if v ∈ R.Ω₁ then ((A v).1, 0) else A v

noncomputable def A1 (f : ℕ → V → Pauli) : V → Pauli := postM R (A0 R f) + restr R.Ω (f R.t)

noncomputable def yfl (f : ℕ → V → Pauli) (yy : ℕ → V → Fin 2) : ℕ → V → Fin 2 :=
  fun s v => yy s v + (if s = R.t + 1 ∧ v ∈ R.Ω₁ then (A1 R f v).1 else 0)

noncomputable def clean (f : ℕ → V → Pauli) : ℕ → V → Pauli := fun s v =>
  if (s + 1 = R.t ∧ v ∈ R.Ω) ∨ (s = R.t ∧ v ∈ R.Ω) then Pauli.I
  else if s = R.t + 1 ∧ v ∈ R.Ω₂ then f s v + A1 R f v + R.correction (eb R f) v
  else f s v

def modg (g : Gate V) (B : V → Pauli) : V → Pauli :=
  fun v => if v ∈ R.Ω₁ ∧ v ∈ g.support then ((B v).1, 0) else B v

def modg' (f : ℕ → V → Pauli) (g : Gate V) (B : V → Pauli) : V → Pauli :=
  fun v => if v ∈ R.Ω₁ ∧ v ∈ g.support then Pauli.I
    else if v ∈ R.Ω₂ ∧ v ∈ g.support then B v + R.correction (eb R f) v else B v

theorem correction_add (z z' : V → Fin 2) :
    R.correction (z + z') = R.correction z + R.correction z' := by
  funext q
  unfold AdaptiveRect.correction
  by_cases hq : q ∈ R.Ω₂
  · simp only [hq, if_true, Pi.add_apply, Prod.mk_add_mk]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> (apply Finset.sum_congr rfl; intro q₁ _; rw [mul_add])
  · simp [hq, Pauli.I]

theorem correction_off (z : V → Fin 2) (v : V) (hv : v ∉ R.Ω₂) : R.correction z v = Pauli.I := by
  simp [AdaptiveRect.correction, hv]

theorem correction_congr (z z' : V → Fin 2) (h : ∀ q ∈ R.Ω₁, z q = z' q) :
    R.correction z = R.correction z' := by
  funext v
  unfold AdaptiveRect.correction
  split_ifs
  · congr 1 <;> (apply Finset.sum_congr rfl; intro q hq; rw [h q hq])
  · rfl

variable (C : Circuit V) (hC : C.IsCliffordCircuit) (hR : R.IsFor C) (hRO : R.IsReadOnce C)

include hC hR in
theorem lbl_inj {q q' : V} (hq : q ∈ R.Ω₁) (hq' : q' ∈ R.Ω₁) (h : R.lbl q = R.lbl q') : q = q' := by
  have h1 := hR.2.2.1 q hq
  have h2 := hR.2.2.1 q' hq'
  rw [h] at h1
  exact (label_unique C hC h1 h2).2

include hC hR in
theorem xfl_lbl (f : ℕ → V → Pauli) (x : Record) (q : V) (hq : q ∈ R.Ω₁) :
    xfl R f x (R.lbl q) = x (R.lbl q) + eb R f q := by
  unfold xfl
  congr 1
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' hq' hne; rw [if_neg]; intro h; exact hne (lbl_inj R C hC hR hq' hq h)
  · intro h; exact absurd hq h

theorem xfl_off (f : ℕ → V → Pauli) (x : Record) (l : ℕ) (hl : ∀ q ∈ R.Ω₁, l ≠ R.lbl q) :
    xfl R f x l = x l := by
  unfold xfl
  rw [Finset.sum_eq_zero, add_zero]
  intro q hq; rw [if_neg (fun h => hl q hq h.symm)]

include hC hR in
theorem layer_t_class (g : Gate V) (hg : g ∈ C.layerAt R.t) :
    (∃ q ∈ R.Ω₁, g = Gate.meas q (R.lbl q)) ∨ (∃ q ∈ R.Ω₂, g = Gate.idle q) ∨
      Disjoint g.support R.Ω := by
  have hok := Alt.layerOK_of C hC R.t (by have := hR.2.1; omega)
  by_cases hd : Disjoint g.support R.Ω
  · exact Or.inr (Or.inr hd)
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨v, hv, hvΩ⟩ := hd
    rcases Finset.mem_union.mp hvΩ with h1 | h2
    · left
      exact ⟨v, h1, unique_gate _ hok.1 hg (hR.2.2.1 v h1) hv (by simp [Gate.support])⟩
    · right; left
      exact ⟨v, h2, unique_gate _ hok.1 hg (hR.2.2.2.1 v h2) hv (by simp [Gate.support])⟩

include hC hR in
theorem layer_t1_class (g : Gate V) (hg : g ∈ C.layerAt (R.t + 1)) :
    (∃ q ∈ R.Ω₁, g = Gate.prep q) ∨
      (∃ U : Record → Op V, g = Gate.ctrl R.Ω₂ U ∧
        ∀ x, ∃ c : ℂ, U x = c • pauliOp (R.correction fun q => x (R.lbl q))) ∨
      Disjoint g.support R.Ω := by
  have hok := Alt.layerOK_of C hC (R.t + 1) (by have := hR.2.1; omega)
  by_cases hd : Disjoint g.support R.Ω
  · exact Or.inr (Or.inr hd)
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨v, hv, hvΩ⟩ := hd
    rcases Finset.mem_union.mp hvΩ with h1 | h2
    · left
      exact ⟨v, h1, unique_gate _ hok.1 hg (hR.2.2.2.2.1 v h1) hv (by simp [Gate.support])⟩
    · right; left
      obtain ⟨U, hU, hUc⟩ := hR.2.2.2.2.2
      exact ⟨U, unique_gate _ hok.1 hg hU hv (by simpa [Gate.support] using h2), hUc⟩

-- gates away from the rectangle do not see the flipped records
include hC hR hRO in
theorem kraus_other (f : ℕ → V → Pauli) (x : Record) (y : V → Fin 2) (s : ℕ) (g : Gate V)
    (hg : g ∈ C.layerAt s) (hmeas : ∀ q l, g = Gate.meas q l → q ∉ R.Ω₁ ∨ s ≠ R.t)
    (hctrl : ∀ S U, g = Gate.ctrl S U → ¬ (s = R.t + 1 ∧ S = R.Ω₂)) :
    Gate.kraus (xfl R f x) y g = Gate.kraus x y g := by
  cases g with
  | idle q => rfl
  | prep q => rfl
  | u1 q U => rfl
  | u2 q₁ q₂ U => rfl
  | meas q l =>
    simp only [Gate.kraus]
    rw [xfl_off R f x l]
    intro q' hq' hl
    subst hl
    have := label_unique C hC hg (hR.2.2.1 q' hq')
    rcases hmeas q (R.lbl q') rfl with h | h
    · exact h (this.2 ▸ hq')
    · exact h this.1
  | ctrl S U =>
    simp only [Gate.kraus]
    exact hRO s S U hg (hctrl S U rfl) _ _ (fun l hl => xfl_off R f x l hl)

include hC hR hRO in
theorem gate_t (f : ℕ → V → Pauli) (x : Record) (y : V → Fin 2) (g : Gate V)
    (hg : g ∈ C.layerAt R.t) (B : V → Pauli) (hB : ∀ v, v ∉ R.Ω → B v = Pauli.I)
    (hB1 : ∀ q ∈ R.Ω₁, (B q).1 = eb R f q) :
    Eqp (Gate.kraus x y g * pauliOp B) (pauliOp (modg R g B) * Gate.kraus (xfl R f x) y g) := by
  have hok := Alt.layerOK_of C hC R.t (by have := hR.2.1; omega)
  rcases layer_t_class R C hC hR g hg with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | hd
  · obtain ⟨c, hc, h⟩ := meas_gate q (x (R.lbl q)) B
    refine ⟨c, hc, ?_⟩
    simp only [Gate.kraus]
    rw [h, xfl_lbl R C hC hR f x q hq, ← hB1 q hq]
    congr 3
    funext v
    unfold modg
    by_cases hv : v = q
    · subst hv; simp [Gate.support, hq]
    · simp [Function.update_of_ne hv, Gate.support, hv]
  · have hq1 : q ∉ R.Ω₁ := fun h => Finset.disjoint_left.mp hR.1 h hq
    have : modg R (Gate.idle q) B = B := by
      funext v; unfold modg
      by_cases hv : v = q
      · subst hv; simp [hq1]
      · simp [Gate.support, hv]
    rw [this]
    exact Eqp.of_eq (by simp [Gate.kraus])
  · have hBg : ∀ v ∈ g.support, B v = Pauli.I := fun v hv =>
      hB v (Finset.disjoint_left.mp hd hv)
    have e1 := pauli_comm_gate g (hok.2.2 g hg) B hBg x y
    have e2 : Gate.kraus (xfl R f x) y g = Gate.kraus x y g := by
      apply kraus_other R C hC hR hRO f x y R.t g hg
      · intro q l hgq; left; subst hgq
        intro hq1
        exact Finset.disjoint_left.mp hd (by simp [Gate.support]) (Finset.mem_union_left _ hq1)
      · intro S U _ h; omega
    have e3 : modg R g B = B := by
      funext v; unfold modg
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact Finset.disjoint_left.mp hd h2 (Finset.mem_union_left _ h1)
    rw [e1, e2, e3]
    exact Eqp.refl _

include hC hR hRO in
theorem layer_t (f : ℕ → V → Pauli) (x : Record) (y : V → Fin 2) :
    ∀ L : List (Gate V), (∀ g ∈ L, g ∈ C.layerAt R.t) →
      ∀ B : V → Pauli, (∀ v, v ∉ R.Ω → B v = Pauli.I) → (∀ q ∈ R.Ω₁, (B q).1 = eb R f q) →
        Eqp ((L.map (Gate.kraus x y)).prod * pauliOp B)
          (pauliOp (fun v => if v ∈ R.Ω₁ ∧ ∃ g ∈ L, v ∈ g.support then ((B v).1, 0) else B v) *
            (L.map (Gate.kraus (xfl R f x) y)).prod) := by
  intro L
  induction L with
  | nil =>
    intro _ B _ _
    simp only [List.map_nil, List.prod_nil, Matrix.one_mul, Matrix.mul_one, List.not_mem_nil,
      false_and, exists_false, and_false, if_false]
    exact Eqp.refl _
  | cons g L ih =>
    intro hL B hB hB1
    have hg := hL g (List.mem_cons_self ..)
    have ih' := ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')) B hB hB1
    set B' : V → Pauli := fun v => if v ∈ R.Ω₁ ∧ ∃ g ∈ L, v ∈ g.support then ((B v).1, 0) else B v
      with hB'
    have hB'1 : ∀ v, v ∉ R.Ω → B' v = Pauli.I := by
      intro v hv
      have hv1 : v ∉ R.Ω₁ := fun h => hv (Finset.mem_union_left _ h)
      simp only [hB', hv1, false_and, if_false]; exact hB v hv
    have hB'2 : ∀ q ∈ R.Ω₁, (B' q).1 = eb R f q := by
      intro q hq
      simp only [hB']
      split_ifs
      · exact hB1 q hq
      · exact hB1 q hq
    have hgate := gate_t R C hC hR hRO f x y g hg B' hB'1 hB'2
    simp only [List.map_cons, List.prod_cons]
    have e : modg R g B' = fun v => if v ∈ R.Ω₁ ∧ ∃ g' ∈ g :: L, v ∈ g'.support then ((B v).1, 0)
        else B v := by
      funext v
      simp only [modg, hB', List.mem_cons, exists_eq_or_imp]
      by_cases h1 : v ∈ R.Ω₁
      · by_cases h2 : v ∈ g.support
        · simp [h1, h2]; split_ifs <;> rfl
        · by_cases h3 : ∃ g' ∈ L, v ∈ g'.support
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
      · simp [h1]
    rw [← e, Matrix.mul_assoc]
    refine Eqp.trans (Eqp.mul_left _ ih') ?_
    rw [← Matrix.mul_assoc]
    refine Eqp.trans (Eqp.mul_right _ hgate) ?_
    rw [Matrix.mul_assoc]
    exact Eqp.refl _

theorem pauli_add_self (P : V → Pauli) : P + P = 0 := by
  funext v
  rw [Pi.add_apply, Pi.zero_apply]
  generalize P v = Q
  obtain ⟨a, b⟩ := Q
  fin_cases a <;> fin_cases b <;> rfl

theorem UM_of_smul_pauli {c : ℂ} {P : V → Pauli}
    (h : c • pauliOp P ∈ Matrix.unitaryGroup (V → Fin 2) ℂ) : UM c := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, pauliOp_unitary, smul_smul] at h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.smul_apply, Matrix.one_apply] at this
  unfold UM; rw [mul_comm]; exact this

include hC hR hRO in
theorem gate_t1 (f : ℕ → V → Pauli) (x : Record) (y y' : V → Fin 2) (g : Gate V)
    (hg : g ∈ C.layerAt (R.t + 1)) (B : V → Pauli) (hB : ∀ v, v ∉ R.Ω → B v = Pauli.I)
    (hy1 : ∀ q ∈ R.Ω₁, q ∈ g.support → y' q = y q + (B q).1)
    (hy2 : ∀ q, q ∉ R.Ω₁ → y' q = y q) :
    Eqp (Gate.kraus x y g * pauliOp B) (pauliOp (modg' R f g B) * Gate.kraus (xfl R f x) y' g) := by
  have hok := Alt.layerOK_of C hC (R.t + 1) (by have := hR.2.1; omega)
  rcases layer_t1_class R C hC hR g hg with ⟨q, hq, rfl⟩ | ⟨U, rfl, hUc⟩ | hd
  · obtain ⟨c, hc, h⟩ := prep_gate q (y q) B
    refine ⟨c, hc, ?_⟩
    simp only [Gate.kraus]
    rw [h, hy1 q hq (by simp [Gate.support])]
    congr 3
    funext v
    unfold modg'
    by_cases hv : v = q
    · subst hv; simp [Gate.support, hq]
    · simp [Function.update_of_ne hv, Gate.support, hv]
  · simp only [Gate.kraus]
    obtain ⟨c₁, h₁⟩ := hUc x
    obtain ⟨c₂, h₂⟩ := hUc (xfl R f x)
    have hu1 := ((hok.2.2 _ hg) x).1
    have hu2 := ((hok.2.2 _ hg) (xfl R f x)).1
    rw [h₁] at hu1
    rw [h₂] at hu2
    have hc₁ := UM_of_smul_pauli hu1
    have hc₂ := UM_of_smul_pauli hu2
    have hz : R.correction (fun q => xfl R f x (R.lbl q)) =
        R.correction (fun q => x (R.lbl q)) + R.correction (eb R f) := by
      rw [← correction_add]
      apply correction_congr
      intro q hq
      rw [xfl_lbl R C hC hR f x q hq]; rfl
    have hmod : modg' R f (Gate.ctrl R.Ω₂ U) B = B + R.correction (eb R f) := by
      funext v
      unfold modg'
      simp only [Gate.support, Pi.add_apply]
      by_cases hv2 : v ∈ R.Ω₂
      · have hv1 : v ∉ R.Ω₁ := fun h => Finset.disjoint_left.mp hR.1 h hv2
        simp [hv1, hv2]
      · simp only [hv2, and_false, if_false]
        rw [correction_off R _ v hv2]
        have : (Pauli.I : Pauli) = 0 := rfl
        rw [this, add_zero]
    rw [hmod, h₁, h₂, hz]
    have e1 : Eqp (c₁ • pauliOp (R.correction fun q => x (R.lbl q)) * pauliOp B)
        (pauliOp (R.correction (fun q => x (R.lbl q)) + B)) := by
      rw [Matrix.smul_mul]
      exact Eqp.trans (Eqp.smul_left hc₁ _) (eqp_pauli _ _ _ rfl)
    have e2 : Eqp (pauliOp (B + R.correction (eb R f)) *
        (c₂ • pauliOp (R.correction (fun q => x (R.lbl q)) + R.correction (eb R f))))
        (pauliOp (R.correction (fun q => x (R.lbl q)) + B)) := by
      rw [Matrix.mul_smul]
      refine Eqp.trans (Eqp.smul_left hc₂ _) (eqp_pauli _ _ _ ?_)
      have h0 := pauli_add_self (R.correction (eb R f))
      calc B + R.correction (eb R f) +
            (R.correction (fun q => x (R.lbl q)) + R.correction (eb R f))
          = R.correction (fun q => x (R.lbl q)) + B +
            (R.correction (eb R f) + R.correction (eb R f)) := by abel
        _ = _ := by rw [h0, add_zero]
    exact e1.trans e2.symm
  · have hBg : ∀ v ∈ g.support, B v = Pauli.I := fun v hv =>
      hB v (Finset.disjoint_left.mp hd hv)
    have e1 := pauli_comm_gate g (hok.2.2 g hg) B hBg x y
    have e3 : modg' R f g B = B := by
      funext v; unfold modg'
      rw [if_neg, if_neg]
      · rintro ⟨h1, h2⟩
        exact Finset.disjoint_left.mp hd h2 (Finset.mem_union_right _ h1)
      · rintro ⟨h1, h2⟩
        exact Finset.disjoint_left.mp hd h2 (Finset.mem_union_left _ h1)
    rw [e1, e3]
    apply Eqp.mul_left
    -- the gate itself sees neither the flipped records nor the flipped resets (up to a phase)
    by_cases hS : ∃ U', g = Gate.ctrl R.Ω₂ U'
    · obtain ⟨U', rfl⟩ := hS
      have he : R.Ω₂ = ∅ := by
        rw [← Finset.disjoint_self_iff_empty]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right hd
      obtain ⟨c₁, hc₁, h₁⟩ := empty_scalar _ (hok.2.2 _ hg) he x y
      obtain ⟨c₂, hc₂, h₂⟩ := empty_scalar _ (hok.2.2 _ hg) he (xfl R f x) y'
      rw [h₁, h₂]
      exact (Eqp.smul_left hc₁ _).trans (Eqp.smul_left hc₂ _).symm
    · apply Eqp.of_eq
      have hy : Gate.kraus (xfl R f x) y' g = Gate.kraus (xfl R f x) y g := by
        cases g with
        | prep q =>
          simp only [Gate.kraus]
          rw [hy2 q (fun h => Finset.disjoint_left.mp hd (by simp [Gate.support])
            (Finset.mem_union_left _ h))]
        | _ => rfl
      rw [hy]
      symm
      apply kraus_other R C hC hR hRO f x y (R.t + 1) g hg
      · intro q l _; right; omega
      · intro S U' hgS h; exact hS ⟨U', by rw [hgS, h.2]⟩

def modL' (f : ℕ → V → Pauli) (L : List (Gate V)) (B : V → Pauli) : V → Pauli := fun v =>
  if v ∈ R.Ω₁ ∧ ∃ g ∈ L, v ∈ g.support then Pauli.I
  else if v ∈ R.Ω₂ ∧ ∃ g ∈ L, v ∈ g.support then B v + R.correction (eb R f) v else B v

include hC hR hRO in
theorem layer_t1 (f : ℕ → V → Pauli) (x : Record) (y y' : V → Fin 2)
    (hy2 : ∀ q, q ∉ R.Ω₁ → y' q = y q) :
    ∀ L : List (Gate V), L.Pairwise (fun g h => Disjoint g.support h.support) →
      (∀ g ∈ L, g ∈ C.layerAt (R.t + 1)) →
      ∀ B : V → Pauli, (∀ v, v ∉ R.Ω → B v = Pauli.I) →
        (∀ q ∈ R.Ω₁, (∃ g ∈ L, q ∈ g.support) → y' q = y q + (B q).1) →
        Eqp ((L.map (Gate.kraus x y)).prod * pauliOp B)
          (pauliOp (modL' R f L B) * (L.map (Gate.kraus (xfl R f x) y')).prod) := by
  intro L
  induction L with
  | nil =>
    intro _ _ B _ _
    have : modL' R f [] B = B := by funext v; simp [modL']
    rw [this]; simp only [List.map_nil, List.prod_nil, Matrix.one_mul, Matrix.mul_one]
    exact Eqp.refl _
  | cons g L ih =>
    intro hpw hL B hB hy
    rw [List.pairwise_cons] at hpw
    have hg := hL g (List.mem_cons_self ..)
    have ih' := ih hpw.2 (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')) B hB
      (fun q hq ⟨g', hg', hqg'⟩ => hy q hq ⟨g', List.mem_cons_of_mem _ hg', hqg'⟩)
    set B' := modL' R f L B with hB'
    have hnotL : ∀ v ∈ g.support, ¬ ∃ g' ∈ L, v ∈ g'.support := by
      rintro v hv ⟨g', hg', hv'⟩
      exact Finset.disjoint_left.mp (hpw.1 g' hg') hv hv'
    have hB'1 : ∀ v, v ∉ R.Ω → B' v = Pauli.I := by
      intro v hv
      have hv1 : v ∉ R.Ω₁ := fun h => hv (Finset.mem_union_left _ h)
      have hv2 : v ∉ R.Ω₂ := fun h => hv (Finset.mem_union_right _ h)
      simp only [hB', modL', hv1, hv2, false_and, if_false]; exact hB v hv
    have hgate := gate_t1 R C hC hR hRO f x y y' g hg B' hB'1
      (fun q hq hqg => by
        have hBq : B' q = B q := by
          simp only [hB', modL', hnotL q hqg, and_false, if_false]
        rw [hBq]; exact hy q hq ⟨g, List.mem_cons_self .., hqg⟩) hy2
    simp only [List.map_cons, List.prod_cons]
    have e : modg' R f g B' = modL' R f (g :: L) B := by
      funext v
      simp only [modg', hB', modL', List.mem_cons, exists_eq_or_imp]
      by_cases hvg : v ∈ g.support
      · have hn := hnotL v hvg
        simp [hvg, hn]
      · simp [hvg]
    rw [← e, Matrix.mul_assoc]
    refine Eqp.trans (Eqp.mul_left _ ih') ?_
    rw [← Matrix.mul_assoc]
    refine Eqp.trans (Eqp.mul_right _ hgate) ?_
    rw [Matrix.mul_assoc]
    exact Eqp.refl _

noncomputable def pend (f : ℕ → V → Pauli) (n : ℕ) : V → Pauli :=
  if n = R.t then A0 R f else if n = R.t + 1 then A1 R f else 0

theorem A0_supp (f : ℕ → V → Pauli) (v : V) (hv : v ∉ R.Ω) : A0 R f v = Pauli.I := by
  unfold A0; split_ifs
  · simp [restr, hv]
  · rfl

theorem A1_supp (f : ℕ → V → Pauli) (v : V) (hv : v ∉ R.Ω) : A1 R f v = Pauli.I := by
  have hv1 : v ∉ R.Ω₁ := fun h => hv (Finset.mem_union_left _ h)
  unfold A1
  simp only [Pi.add_apply, postM, hv1, if_false, A0_supp R f v hv, restr, hv]
  rfl

include hC hR hRO in
theorem layer_other (f : ℕ → V → Pauli) (x : Record) (yy : ℕ → V → Fin 2) (s : ℕ)
    (h1 : s ≠ R.t) (h2 : s ≠ R.t + 1) :
    layerKraus (C.layerAt s) (xfl R f x) (yfl R f yy s) = layerKraus (C.layerAt s) x (yy s) := by
  have hy : yfl R f yy s = yy s := by
    funext v; simp [yfl, h2]
  rw [hy]
  unfold layerKraus
  congr 1
  apply List.map_congr_left
  intro g hg
  exact kraus_other R C hC hR hRO f x (yy s) s g hg (fun _ _ _ => Or.inr h1)
    (fun _ _ _ h => h2 h.1)

include hC hR hRO in
theorem kp_one (f : ℕ → V → Pauli) (x : Record) (yy : ℕ → V → Fin 2) :
    ∀ n ≤ C.depth, Eqp (Kp C f x yy n)
      (pauliOp (pend R f n) * Kp C (clean R f) (xfl R f x) (yfl R f yy) n) := by
  have htD := hR.2.1
  intro n
  induction n with
  | zero =>
    intro _
    have : pend R f 0 = 0 := by
      unfold pend
      by_cases h : R.t = 0
      · rw [if_pos h.symm]; unfold A0; rw [if_neg (show ¬ (1 ≤ R.t) by omega)]
      · rw [if_neg (show ¬ (0 = R.t) by omega), if_neg (show ¬ (0 = R.t + 1) by omega)]
    rw [this, pauliOp_zero]
    simp only [Kp, List.range_zero, List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_mul]
    exact Eqp.refl _
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    rw [Kp_succ, Kp_succ]
    refine Eqp.trans (Eqp.mul_left _ ih') ?_
    set g := clean R f with hgdef
    set K' := Kp C g (xfl R f x) (yfl R f yy) n
    -- it suffices to treat the layer
    suffices key : Eqp (pauliOp (f n) * (layerKraus (C.layerAt n) x (yy n) * pauliOp (pend R f n)))
        (pauliOp (pend R f (n + 1)) * (pauliOp (g n) *
          layerKraus (C.layerAt n) (xfl R f x) (yfl R f yy n))) by
      have := Eqp.mul_right K' key
      simp only [Matrix.mul_assoc] at this ⊢
      exact this
    by_cases hA : n = R.t
    · -- the measurement layer
      subst hA
      have hp1 : pend R f R.t = A0 R f := by simp [pend]
      have hp2 : pend R f (R.t + 1) = A1 R f := by simp [pend]
      rw [hp1, hp2]
      have hyt : yfl R f yy R.t = yy R.t := by funext v; simp [yfl]
      rw [hyt]
      have hlay := layer_t R C hC hR hRO f x (yy R.t) (C.layerAt R.t) (fun g hg => hg) (A0 R f)
        (A0_supp R f) (by
          intro q hq
          have hqΩ : q ∈ R.Ω := Finset.mem_union_left _ hq
          unfold A0 eb
          by_cases ht : 1 ≤ R.t
          · rw [if_pos ht, if_pos ⟨hq, ht⟩]; simp only [restr, if_pos hqΩ]
          · rw [if_neg ht, if_neg (fun h => ht h.2)]; rfl)
      have hpost : (fun v => if v ∈ R.Ω₁ ∧ ∃ g ∈ C.layerAt R.t, v ∈ g.support then
          ((A0 R f v).1, 0) else A0 R f v) = postM R (A0 R f) := by
        funext v
        unfold postM
        by_cases hv : v ∈ R.Ω₁
        · rw [if_pos ⟨hv, ⟨_, hR.2.2.1 v hv, by simp [Gate.support]⟩⟩, if_pos hv]
        · rw [if_neg (fun h => hv h.1), if_neg hv]
      rw [hpost] at hlay
      unfold layerKraus
      refine Eqp.trans (Eqp.mul_left _ hlay) ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      apply Eqp.mul_right
      have hg : g R.t = restrC R.Ω (f R.t) := by
        funext v; simp only [hgdef, clean, restrC]
        by_cases hv : v ∈ R.Ω
        · simp [hv]
        · simp [hv]
      rw [hg]
      refine (eqp_pauli _ _ (f R.t + postM R (A0 R f)) rfl).trans
        (eqp_pauli _ _ _ ?_).symm
      unfold A1
      rw [add_assoc, restr_add, add_comm]
    by_cases hB : n = R.t + 1
    · -- the reset and correction layer
      subst hB
      have hp1 : pend R f (R.t + 1) = A1 R f := by simp [pend]
      have hp2 : pend R f (R.t + 1 + 1) = 0 := by
        unfold pend
        rw [if_neg (show ¬ (R.t + 1 + 1 = R.t) by omega), if_neg (show ¬ (R.t + 1 + 1 = R.t + 1) by omega)]
      rw [hp1, hp2, pauliOp_zero, Matrix.one_mul]
      have hok := Alt.layerOK_of C hC (R.t + 1) (by omega)
      have hlay := layer_t1 R C hC hR hRO f x (yy (R.t + 1)) (yfl R f yy (R.t + 1))
        (fun q hq => by simp [yfl, hq]) (C.layerAt (R.t + 1)) hok.1 (fun g hg => hg) (A1 R f)
        (A1_supp R f) (fun q hq _ => by simp [yfl, hq])
      unfold layerKraus
      refine Eqp.trans (Eqp.mul_left _ hlay) ?_
      rw [← Matrix.mul_assoc]
      apply Eqp.mul_right
      apply eqp_pauli
      funext v
      obtain ⟨U, hU, _⟩ := hR.2.2.2.2.2
      have hcov1 : v ∈ R.Ω₁ → ∃ g ∈ C.layerAt (R.t + 1), v ∈ g.support :=
        fun h => ⟨_, hR.2.2.2.2.1 v h, by simp [Gate.support]⟩
      have hcov2 : v ∈ R.Ω₂ → ∃ g ∈ C.layerAt (R.t + 1), v ∈ g.support :=
        fun h => ⟨_, hU, by simpa [Gate.support] using h⟩
      have hI : (Pauli.I : Pauli) = 0 := rfl
      have hne1 : ¬ (R.t + 1 + 1 = R.t) := by omega
      have hne2 : ¬ (R.t + 1 = R.t) := by omega
      simp only [Pi.add_apply, hgdef, clean, modL']
      by_cases hv1 : v ∈ R.Ω₁
      · have hv2 : v ∉ R.Ω₂ := fun h => Finset.disjoint_left.mp hR.1 hv1 h
        simp [hv1, hv2, hcov1 hv1, hI, hne1, hne2]
      · by_cases hv2 : v ∈ R.Ω₂
        · simp [hv1, hv2, hcov2 hv2, hne1, hne2]
          abel
        · have hv : v ∉ R.Ω := by
            intro h; rcases Finset.mem_union.mp h with h | h
            · exact hv1 h
            · exact hv2 h
          simp [hv1, hv2, A1_supp R f v hv, hI, hne1, hne2]
    · -- the other layers
      rw [layer_other R C hC hR hRO f x yy n hA hB]
      have hp1 : pend R f n = 0 := by simp [pend, hA, hB]
      rw [hp1, pauliOp_zero, Matrix.mul_one, ← Matrix.mul_assoc]
      apply Eqp.mul_right
      by_cases hC1 : n + 1 = R.t
      · have hp2 : pend R f (n + 1) = A0 R f := by simp [pend, hC1]
        rw [hp2]
        apply Eqp.symm
        apply eqp_pauli
        have ht : 1 ≤ R.t := by omega
        have hn : R.t - 1 = n := by omega
        funext v
        simp only [Pi.add_apply, A0, if_pos ht, hn, restr, hgdef, clean]
        by_cases hv : v ∈ R.Ω
        · rw [if_pos hv, if_pos (Or.inl ⟨hC1, hv⟩)]; rw [show (Pauli.I : Pauli) = 0 from rfl, add_zero]
        · rw [if_neg hv, if_neg (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact hv h), if_neg (by omega)]
          rw [show (Pauli.I : Pauli) = 0 from rfl, zero_add]
      · have hp2 : pend R f (n + 1) = 0 := by
          unfold pend
          rw [if_neg (show ¬ (n + 1 = R.t) from hC1), if_neg (show ¬ (n + 1 = R.t + 1) by omega)]
        rw [hp2, pauliOp_zero, Matrix.one_mul]
        have hg : g n = f n := by
          funext v; simp only [hgdef, clean]
          rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega), if_neg (by omega)]
        rw [hg]
        exact Eqp.refl _

theorem label_mem (q : V) (l s : ℕ) (h : Gate.meas q l ∈ C.layerAt s) : l ∈ C.measLabels := by
  have hs : s < C.depth := by
    by_contra hs
    unfold Circuit.layerAt at h
    rw [List.getD_eq_default _ _ (by unfold Circuit.depth at hs; omega)] at h
    simp at h
  unfold Circuit.measLabels Circuit.measLabelList
  rw [List.mem_toFinset, List.mem_filterMap]
  exact ⟨_, (mem_flatten_iff C _).mpr ⟨s, hs, h⟩, rfl⟩

include hC hR hRO in
theorem chan_one (f : ℕ → V → Pauli) (hf : ∀ s, C.depth ≤ s → f s = fun _ => Pauli.I) :
    C.noisyChannel (toFault f : Fault C.depth V) =
      C.noisyChannel (toFault (clean R f) : Fault C.depth V) := by
  have htD := hR.2.1
  have hfC : InflK.extF (toFault f : Fault C.depth V) = f := by
    funext s
    unfold InflK.extF toFault
    by_cases hs : s < C.depth
    · rw [dif_pos hs]
    · rw [dif_neg hs, hf s (by omega)]
  have hgC : InflK.extF (toFault (clean R f) : Fault C.depth V) = clean R f := by
    funext s
    unfold InflK.extF toFault
    by_cases hs : s < C.depth
    · rw [dif_pos hs]
    · rw [dif_neg hs]
      funext v
      simp only [clean]
      rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega), if_neg (by omega), hf s (by omega)]
  let δ : C.measLabels → Fin 2 := fun l => ∑ q ∈ R.Ω₁, if R.lbl q = l.1 then eb R f q else 0
  let δy : Fin C.depth → V → Fin 2 := fun s v =>
    if s.val = R.t + 1 ∧ v ∈ R.Ω₁ then (A1 R f v).1 else 0
  have hext : ∀ x : C.measLabels → Fin 2, C.extLabels (x + δ) = xfl R f (C.extLabels x) := by
    intro x; funext l
    unfold Circuit.extLabels xfl
    by_cases hl : l ∈ C.measLabels
    · simp only [dif_pos hl, Pi.add_apply, δ]
    · simp only [dif_neg hl, zero_add]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      rw [if_neg]
      intro h
      exact hl (h ▸ label_mem C q (R.lbl q) R.t (hR.2.2.1 q hq))
  have hy : ∀ y : Fin C.depth → V → Fin 2, InflK.extY (y + δy) = yfl R f (InflK.extY y) := by
    intro y; funext s v
    unfold InflK.extY yfl
    by_cases hs : s < C.depth
    · simp only [dif_pos hs, Pi.add_apply, δy]
    · simp only [dif_neg hs, Pi.zero_apply, zero_add]
      rw [if_neg (show ¬ (s = R.t + 1 ∧ v ∈ R.Ω₁) by omega)]
  have hvalid : ∀ y : Fin C.depth → V → Fin 2, (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) ↔
      (∀ t v, (y + δy) t v ≠ 0 → C.IsPrepAt t v) := by
    have hδ : ∀ t v, δy t v ≠ 0 → C.IsPrepAt t v := by
      intro t v h
      simp only [δy] at h
      split_ifs at h with hc
      · unfold Circuit.IsPrepAt; rw [hc.1]; exact hR.2.2.2.2.1 v hc.2
      · exact absurd rfl h
    intro y
    constructor
    · intro h t v hv
      by_cases h0 : δy t v = 0
      · apply h t v; simpa [Pi.add_apply, h0] using hv
      · exact hδ t v h0
    · intro h t v hv
      by_cases h0 : δy t v = 0
      · apply h t v; simpa [Pi.add_apply, h0] using hv
      · exact hδ t v h0
  funext ρ
  unfold Circuit.noisyChannel Circuit.noisyBranch
  apply Fintype.sum_equiv (Equiv.addRight δ)
  intro x
  apply Fintype.sum_equiv (Equiv.addRight δy)
  intro y
  simp only [Equiv.coe_addRight]
  by_cases h1 : ∀ t v, y t v ≠ 0 → C.IsPrepAt t v
  · have h2 := (hvalid y).mp h1
    rw [if_pos h1]
    simp only [eq_true h2, ↓reduceIte]
    rw [noisyKraus_Kp, noisyKraus_Kp, hfC, hgC, hext, hy]
    obtain ⟨c, hc, hK⟩ := kp_one R C hC hR hRO f (C.extLabels x) (InflK.extY y) C.depth le_rfl
    have hp : pend R f C.depth = 0 := by
      unfold pend
      rw [if_neg (show ¬ (C.depth = R.t) by omega), if_neg (show ¬ (C.depth = R.t + 1) by omega)]
    rw [hp, pauliOp_zero, Matrix.one_mul] at hK
    rw [hK, conj_UM hc]
  · have h2 : ¬ ∀ t v, (y + δy) t v ≠ 0 → C.IsPrepAt t v := fun h => h1 ((hvalid y).mpr h)
    rw [if_neg h1]
    simp only [eq_false h2, ↓reduceIte]

end one

/-! ## All rectangles -/

section multi

variable {m : ℕ} (R : Fin m → AdaptiveRect V)

open Classical in
noncomputable def cutA (f : ℕ → V → Pauli) (k : ℕ) : ℕ → V → Pauli := fun s v =>
  (if ∃ j : Fin m, j.val < k ∧ ((s + 1 = (R j).t ∧ v ∈ (R j).Ω) ∨ (s = (R j).t ∧ v ∈ (R j).Ω))
    then Pauli.I else f s v) +
  ∑ j : Fin m, (if j.val < k ∧ s = (R j).t + 1 ∧ v ∈ (R j).Ω₂ then
    A1 (R j) f v + (R j).correction (eb (R j) f) v else Pauli.I)

theorem sum_split_gen {k : ℕ} (hk : k < m) (P : Fin m → Prop) [DecidablePred P] (a : Fin m → Pauli) :
    ∑ j : Fin m, (if j.val < k + 1 ∧ P j then a j else Pauli.I) =
      ∑ j : Fin m, (if j.val < k ∧ P j then a j else Pauli.I) +
        (if P ⟨k, hk⟩ then a ⟨k, hk⟩ else Pauli.I) := by
  have e : ∀ j : Fin m, (if j.val < k + 1 ∧ P j then a j else Pauli.I) =
      (if j.val < k ∧ P j then a j else Pauli.I) +
        (if j = ⟨k, hk⟩ then (if P j then a j else Pauli.I) else Pauli.I) := by
    intro j
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      have h1 : ¬ (k < k ∧ P ⟨k, hk⟩) := fun h => Nat.lt_irrefl k h.1
      have h2 : (k < k + 1 ∧ P ⟨k, hk⟩) ↔ P ⟨k, hk⟩ := by simp
      simp only [h2, if_neg h1, if_true, pauliI_zero, zero_add]
    · have hjk : j.val ≠ k := fun h => hj (Fin.ext h)
      have hiff : j.val < k + 1 ↔ j.val < k := by omega
      simp only [hiff, if_neg hj, pauliI_zero, add_zero]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj; rw [if_neg hj]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mem_left {Rj : AdaptiveRect V} {s : ℕ} {v : V} (h : s + 1 = Rj.t ∧ v ∈ Rj.Ω) : Rj.Mem s v :=
  ⟨by omega, by omega, h.2⟩

theorem mem_int {Rj : AdaptiveRect V} {s : ℕ} {v : V} (h : s = Rj.t ∧ v ∈ Rj.Ω) : Rj.Mem s v :=
  ⟨by omega, by omega, h.2⟩

theorem mem_right {Rj : AdaptiveRect V} {s : ℕ} {v : V} (h : s = Rj.t + 1 ∧ v ∈ Rj.Ω₂) :
    Rj.Mem s v := ⟨by omega, by omega, Finset.mem_union_right _ h.2⟩

theorem eq_of_memA (hdisj : PairwiseDisjointAdaptiveRects R) {i j : Fin m} {s : ℕ} {v : V}
    (hi : (R i).Mem s v) (hj : (R j).Mem s v) : i = j := by
  by_contra hne; exact hdisj i j hne s v ⟨hi, hj⟩

/-- on the wires of a rectangle not yet cleaned, the partially cleaned noise is the original one -/
theorem cutA_wire (hdisj : PairwiseDisjointAdaptiveRects R) (f : ℕ → V → Pauli) (k : ℕ)
    (hk : k < m) (s : ℕ) (v : V) (hm : (R ⟨k, hk⟩).Mem s v) : cutA R f k s v = f s v := by
  unfold cutA
  rw [if_neg, sum_I, pauliI_zero, add_zero]
  · intro j _
    rw [if_neg]
    rintro ⟨hj, hr⟩
    have := eq_of_memA R hdisj (mem_right hr) hm
    rw [this] at hj; simp at hj
  · rintro ⟨j, hj, hc⟩
    have hmj : (R j).Mem s v := by
      rcases hc with h | h
      · exact mem_left h
      · exact mem_int h
    have := eq_of_memA R hdisj hmj hm
    rw [this] at hj; simp at hj

theorem A1_congr (Rj : AdaptiveRect V) (f g : ℕ → V → Pauli)
    (h1 : ∀ v ∈ Rj.Ω, 1 ≤ Rj.t → g (Rj.t - 1) v = f (Rj.t - 1) v)
    (h2 : ∀ v ∈ Rj.Ω, g Rj.t v = f Rj.t v) : A1 Rj g = A1 Rj f := by
  funext v
  by_cases hv : v ∈ Rj.Ω
  · unfold A1 postM A0
    simp only [Pi.add_apply, restr, hv, if_true]
    by_cases ht : 1 ≤ Rj.t
    · simp only [ht, if_true, restr, hv, h1 v hv ht, h2 v hv]
    · simp only [ht, if_false, h2 v hv]
  · rw [A1_supp Rj g v hv, A1_supp Rj f v hv]

theorem eb_congr (Rj : AdaptiveRect V) (f g : ℕ → V → Pauli)
    (h1 : ∀ v ∈ Rj.Ω, 1 ≤ Rj.t → g (Rj.t - 1) v = f (Rj.t - 1) v) : eb Rj g = eb Rj f := by
  funext q
  unfold eb
  split_ifs with h
  · rw [h1 q (Finset.mem_union_left _ h.1) h.2]
  · rfl

open Classical in
theorem cut_stepA (hdisj : PairwiseDisjointAdaptiveRects R) (f : ℕ → V → Pauli) (k : ℕ) (hk : k < m) :
    clean (R ⟨k, hk⟩) (cutA R f k) = cutA R f (k + 1) := by
  set kk : Fin m := ⟨k, hk⟩ with hkk
  have hw : ∀ s v, (R kk).Mem s v → cutA R f k s v = f s v :=
    fun s v hm => cutA_wire R hdisj f k hk s v hm
  have hA1 : A1 (R kk) (cutA R f k) = A1 (R kk) f := by
    apply A1_congr
    · intro v hv ht; exact hw _ v ⟨by omega, by omega, hv⟩
    · intro v hv; exact hw _ v ⟨by omega, by omega, hv⟩
  have heb : eb (R kk) (cutA R f k) = eb (R kk) f := by
    apply eb_congr
    intro v hv ht; exact hw _ v ⟨by omega, by omega, hv⟩
  funext s v
  unfold clean
  rw [hA1, heb]
  have hsplit := sum_split_gen hk (fun j => s = (R j).t + 1 ∧ v ∈ (R j).Ω₂)
    (fun j => A1 (R j) f v + (R j).correction (eb (R j) f) v)
  rw [← hkk] at hsplit
  have hex : (∃ j : Fin m, j.val < k + 1 ∧ ((s + 1 = (R j).t ∧ v ∈ (R j).Ω) ∨ (s = (R j).t ∧ v ∈ (R j).Ω))) ↔
      (∃ j : Fin m, j.val < k ∧ ((s + 1 = (R j).t ∧ v ∈ (R j).Ω) ∨ (s = (R j).t ∧ v ∈ (R j).Ω))) ∨
        ((s + 1 = (R kk).t ∧ v ∈ (R kk).Ω) ∨ (s = (R kk).t ∧ v ∈ (R kk).Ω)) := by
    constructor
    · rintro ⟨j, hj, hc⟩
      by_cases hjk : j.val < k
      · exact Or.inl ⟨j, hjk, hc⟩
      · have : j = kk := Fin.ext (by simp [hkk]; omega)
        rw [this] at hc; exact Or.inr hc
    · rintro (⟨j, hj, hc⟩ | hc)
      · exact ⟨j, by omega, hc⟩
      · exact ⟨kk, by simp [hkk], hc⟩
  have hnone : ∀ j : Fin m, j.val < k → (R kk).Mem s v →
      ¬ ((s + 1 = (R j).t ∧ v ∈ (R j).Ω) ∨ (s = (R j).t ∧ v ∈ (R j).Ω)) := by
    intro j hj hm hc
    have hmj : (R j).Mem s v := by
      rcases hc with h | h
      · exact mem_left h
      · exact mem_int h
    have := eq_of_memA R hdisj hmj hm
    rw [this] at hj; simp [hkk] at hj
  have hnone2 : ∀ j : Fin m, j.val < k → (R kk).Mem s v → ¬ (s = (R j).t + 1 ∧ v ∈ (R j).Ω₂) := by
    intro j hj hm hc
    have := eq_of_memA R hdisj (mem_right hc) hm
    rw [this] at hj; simp [hkk] at hj
  by_cases hc : (s + 1 = (R kk).t ∧ v ∈ (R kk).Ω) ∨ (s = (R kk).t ∧ v ∈ (R kk).Ω)
  · rw [if_pos hc]
    have hm : (R kk).Mem s v := by
      rcases hc with h | h
      · exact mem_left h
      · exact mem_int h
    unfold cutA
    rw [if_pos (hex.mpr (Or.inr hc)), hsplit, sum_I, if_neg]
    · rfl
    · rintro ⟨h1, _⟩; rcases hc with h | h <;> omega
    · intro j _
      rw [if_neg]
      rintro ⟨hj, hr⟩
      exact hnone2 j hj hm hr
  · rw [if_neg hc]
    by_cases hr : s = (R kk).t + 1 ∧ v ∈ (R kk).Ω₂
    · rw [if_pos hr]
      have hm : (R kk).Mem s v := mem_right hr
      rw [hw s v hm]
      unfold cutA
      rw [if_neg, hsplit, sum_I, if_pos hr]
      · rw [pauliI_zero, zero_add, add_assoc]
      · intro j _
        rw [if_neg]
        rintro ⟨hj, hr'⟩
        exact hnone2 j hj hm hr'
      · intro h
        rcases hex.mp h with ⟨j, hj, hcj⟩ | hcj
        · exact hnone j hj hm hcj
        · exact hc hcj
    · rw [if_neg hr]
      unfold cutA
      rw [hsplit, if_neg hr, pauliI_zero, add_zero]
      congr 1
      apply if_congr _ rfl rfl
      constructor
      · intro h; exact hex.mpr (Or.inl h)
      · intro h
        rcases hex.mp h with h' | h'
        · exact h'
        · exact absurd h' hc

theorem cutA_zero (f : ℕ → V → Pauli) : cutA R f 0 = f := by
  funext s v
  unfold cutA
  rw [if_neg (by rintro ⟨j, hj, _⟩; omega), sum_I]
  · rw [pauliI_zero, add_zero]
  · intro j _; rw [if_neg (by omega)]

theorem cutA_out (C : Circuit V) (hR : ∀ j, (R j).IsFor C) (f : ℕ → V → Pauli)
    (hf : ∀ s, C.depth ≤ s → f s = fun _ => Pauli.I) (k s : ℕ) (hs : C.depth ≤ s) :
    cutA R f k s = fun _ => Pauli.I := by
  funext v
  unfold cutA
  rw [if_neg, sum_I]
  · rw [hf s hs]; rfl
  · intro j _
    rw [if_neg]
    rintro ⟨_, h, _⟩
    have := (hR j).2.1
    omega
  · rintro ⟨j, _, hc⟩
    have := (hR j).2.1
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem chan_cutA (C : Circuit V) (hC : C.IsCliffordCircuit) (hdisj : PairwiseDisjointAdaptiveRects R)
    (hR : ∀ j, (R j).IsFor C ∧ (R j).IsReadOnce C) (f : ℕ → V → Pauli)
    (hf : ∀ s, C.depth ≤ s → f s = fun _ => Pauli.I) (k : ℕ) (hk : k ≤ m) :
    C.noisyChannel (toFault f : Fault C.depth V) =
      C.noisyChannel (toFault (cutA R f k) : Fault C.depth V) := by
  induction k with
  | zero => rw [cutA_zero]
  | succ k ih =>
    rw [ih (by omega)]
    have hkm : k < m := by omega
    rw [chan_one (R ⟨k, hkm⟩) C hC (hR _).1 (hR _).2 (cutA R f k)
      (cutA_out R C (fun j => (hR j).1) f hf k), cut_stepA R hdisj f k hkm]

theorem cutA_supp (hdisj : PairwiseDisjointAdaptiveRects R) (f : ℕ → V → Pauli) (j : Fin m)
    (s : ℕ) (v : V) (hc : (R j).OnLeft s v ∨ (R j).InInterior s v) :
    cutA R f m s v = Pauli.I := by
  have hc' : (s + 1 = (R j).t ∧ v ∈ (R j).Ω) ∨ (s = (R j).t ∧ v ∈ (R j).Ω) := hc
  have hm : (R j).Mem s v := by
    rcases hc' with h | h
    · exact mem_left h
    · exact mem_int h
  unfold cutA
  rw [if_pos ⟨j, j.isLt, hc'⟩, sum_I]
  · rfl
  · intro j' _
    rw [if_neg]
    rintro ⟨_, hr⟩
    have := eq_of_memA R hdisj (mem_right hr) hm
    subst this
    rcases hc' with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

end multi

theorem mem_supp {D : ℕ} (F : Fault D V) (w : Fin D × V) : w ∈ F.supp ↔ F w.1 w.2 ≠ Pauli.I := by
  simp [Fault.supp]

theorem ls_pull {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ} (F G : Ω → Fault D V)
    (p : ℝ) (hF : IsLocalStochastic μ F p) (hGm : Measurable G)
    (φ : Fin D × V → Fin D × V) (hφ : ∀ ω w, G ω w.1 w.2 ≠ Pauli.I → F ω (φ w).1 (φ w).2 ≠ Pauli.I)
    (hinj : ∀ w w', φ w = φ w' → (∃ ω, G ω w.1 w.2 ≠ Pauli.I) → (∃ ω, G ω w'.1 w'.2 ≠ Pauli.I) →
      w = w') : IsLocalStochastic μ G p := by
  refine ⟨hGm, fun W => ?_⟩
  by_cases hact : ∀ w ∈ W, ∃ ω, G ω w.1 w.2 ≠ Pauli.I
  · have hinjW : Set.InjOn φ W := fun w hw w' hw' h => hinj w w' h (hact w hw) (hact w' hw')
    calc μ {ω | W ⊆ (G ω).supp} ≤ μ {ω | W.image φ ⊆ (F ω).supp} := by
          apply measure_mono
          intro ω hω
          simp only [Set.mem_setOf_eq] at hω ⊢
          intro w' hw'
          rw [Finset.mem_image] at hw'
          obtain ⟨w, hw, rfl⟩ := hw'
          rw [mem_supp]
          exact hφ ω w ((mem_supp _ w).mp (hω hw))
      _ ≤ ENNReal.ofReal (p ^ (W.image φ).card) := hF.2 _
      _ = ENNReal.ofReal (p ^ W.card) := by rw [Finset.card_image_of_injOn hinjW]
  · push Not at hact
    obtain ⟨w, hw, hw'⟩ := hact
    have : {ω | W ⊆ (G ω).supp} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      exact (mem_supp _ w).mp (hsub hw) (hw' ω)
    rw [this, measure_empty]; exact bot_le

section final

variable {m : ℕ} (R : Fin m → AdaptiveRect V)

open Classical in
noncomputable def Fout {D : ℕ} (F₀ : Fault D V) : Fault D V := fun s v =>
  if ∃ j : Fin m, j.val < m ∧ ((s.val + 1 = (R j).t ∧ v ∈ (R j).Ω) ∨ (s.val = (R j).t ∧ v ∈ (R j).Ω))
  then Pauli.I else F₀ s v

noncomputable def Gf {D : ℕ} (F₀ : Fault D V) : Fault D V := fun s v =>
  ∑ j : Fin m, (if s.val = (R j).t + 1 ∧ v ∈ (R j).Ω₂ ∧ 1 ≤ (R j).t then
    InflK.extF F₀ ((R j).t - 1) v else Pauli.I)

noncomputable def Hf {D : ℕ} (F₀ : Fault D V) : Fault D V := fun s v =>
  ∑ j : Fin m, (if s.val = (R j).t + 1 ∧ v ∈ (R j).Ω₂ then InflK.extF F₀ (R j).t v else Pauli.I)

theorem eb_flip {D : ℕ} (Rj : AdaptiveRect V) (F₀ : Fault D V) :
    eb Rj (InflK.extF F₀) = Rj.flipBits F₀ := by
  funext q
  unfold eb AdaptiveRect.flipBits Fault.at InflK.extF
  split_ifs <;> rfl

theorem cutA_decomp (hd : ∀ j, Disjoint (R j).Ω₁ (R j).Ω₂) {D : ℕ} (F₀ : Fault D V)
    (s : Fin D) (v : V) :
    cutA R (InflK.extF F₀) m s.val v =
      Fout R F₀ s v + Gf R F₀ s v + Hf R F₀ s v + measFlipNoise R F₀ s v := by
  unfold cutA
  have e1 : (if ∃ j : Fin m, j.val < m ∧ ((s.val + 1 = (R j).t ∧ v ∈ (R j).Ω) ∨
      (s.val = (R j).t ∧ v ∈ (R j).Ω)) then Pauli.I else InflK.extF F₀ s.val v) = Fout R F₀ s v := by
    unfold Fout
    simp only [InflK.extF, dif_pos s.isLt]
  rw [e1, add_assoc, add_assoc]
  congr 1
  unfold Gf Hf measFlipNoise
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hc : s.val = (R j).t + 1 ∧ v ∈ (R j).Ω₂
  · have hv1 : v ∉ (R j).Ω₁ := fun h => Finset.disjoint_left.mp (hd j) h hc.2
    have hvΩ : v ∈ (R j).Ω := Finset.mem_union_right _ hc.2
    rw [if_pos ⟨j.isLt, hc⟩, if_pos hc, if_pos hc, eb_flip]
    unfold A1 postM A0
    simp only [Pi.add_apply, hv1, if_false, restr, hvΩ, if_true]
    by_cases ht : 1 ≤ (R j).t
    · rw [if_pos ht, if_pos ⟨hc.1, hc.2, ht⟩]
      simp only [restr, hvΩ, if_true]
      abel
    · rw [if_neg ht, if_neg (fun h => ht h.2.2)]
      simp only [Pi.zero_apply, pauliI_zero]
      abel
  · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc, if_neg hc]
    rfl

end final

end Ad

open Ad Cl in
/-- Lemma 5.1.5 (arXiv:2604.05870v1, p. 45). -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsCliffordCircuit) {m : ℕ} (R : Fin m → AdaptiveRect V)
    (hdisj : PairwiseDisjointAdaptiveRects R) (hR : ∀ j, (R j).IsFor C ∧ (R j).IsReadOnce C)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) :
    let Umax : ℕ := Finset.univ.sup fun j => (R j).Ω₁.card
    let Vmax : ℕ := Finset.univ.sup fun j => (R j).Ω₂.card
    ∃ F' : Ω → Fault C.depth V,
      IsLocalStochastic μ F' (5 * (max p (((Umax : ℝ) * p) ^ (1 / (Vmax : ℝ)))) ^ (1 / 5 : ℝ)) ∧
      (∀ ω, C.noisyChannel (F ω) = C.noisyChannel (F' ω)) ∧
      ∀ ω j, ∀ w ∈ (F' ω).supp,
        ¬ ((R j).OnLeft w.1.val w.2 ∨ (R j).InInterior w.1.val w.2) := by
  intro Umax Vmax
  set q : ℝ := ((Umax : ℝ) * p) ^ (1 / (Vmax : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hd : ∀ j, Disjoint (R j).Ω₁ (R j).Ω₂ := fun j => (hR j).1.1
  have hext : ∀ ω, (toFault (InflK.extF (F ω)) : Fault C.depth V) = F ω := by
    intro ω; funext s v; simp [toFault, InflK.extF, s.isLt]
  have hf0 : ∀ ω, ∀ s, C.depth ≤ s → InflK.extF (F ω) s = fun _ => Pauli.I := by
    intro ω s hs; unfold InflK.extF; rw [dif_neg (by omega)]
  refine ⟨fun ω => toFault (cutA R (InflK.extF (F ω)) m), ?_, ?_, ?_⟩
  rotate_left
  · intro ω
    conv_lhs => rw [← hext ω]
    exact chan_cutA R C hC hdisj hR _ (hf0 ω) m le_rfl
  · intro ω j w hw hc
    rw [mem_supp] at hw
    exact hw (cutA_supp R hdisj _ j w.1.val w.2 hc)
  -- local stochasticity
  have hL := FTOneShotEnt.claim_5_1_6 C hC R hdisj hR μ p hp0 hp1 F hF
  have hFout : IsLocalStochastic μ (fun ω => Fout R (F ω)) p := by
    refine (FTOneShotEnt.lemma_2_4_2 C.depth μ).1 F _ p hF
      (by exact (measurable_of_countable (fun F₀ : Fault C.depth V => Fout R F₀)).comp hF.1) ?_
    intro ω w hw
    rw [mem_supp] at hw ⊢
    unfold Fout at hw
    split_ifs at hw
    · exact absurd rfl hw
    · exact hw
  have hG : IsLocalStochastic μ (fun ω => Gf R (F ω)) p := by
    apply ls_pull μ F _ p hF
      ((measurable_of_countable (fun F₀ : Fault C.depth V => Gf R F₀)).comp hF.1)
      (fun w => (⟨w.1.val - 2, by omega⟩, w.2))
    · intro ω w hw
      unfold Gf at hw
      obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hw
      split_ifs at hj with hc
      · unfold InflK.extF at hj
        split_ifs at hj with hs
        · have : (⟨(R j).t - 1, hs⟩ : Fin C.depth) = ⟨w.1.val - 2, by omega⟩ := Fin.ext (by simp; omega)
          rw [this] at hj; exact hj
        · exact absurd rfl hj
      · exact absurd rfl hj
    · intro w w' h ⟨ω, hw⟩ ⟨ω', hw'⟩
      have a1 : 2 ≤ w.1.val := by
        unfold Gf at hw
        obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hw
        split_ifs at hj with hc
        · omega
        · exact absurd rfl hj
      have a2 : 2 ≤ w'.1.val := by
        unfold Gf at hw'
        obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hw'
        split_ifs at hj with hc
        · omega
        · exact absurd rfl hj
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext (by omega)) h.2
  have hH : IsLocalStochastic μ (fun ω => Hf R (F ω)) p := by
    apply ls_pull μ F _ p hF
      ((measurable_of_countable (fun F₀ : Fault C.depth V => Hf R F₀)).comp hF.1)
      (fun w => (⟨w.1.val - 1, by omega⟩, w.2))
    · intro ω w hw
      unfold Hf at hw
      obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hw
      split_ifs at hj with hc
      · unfold InflK.extF at hj
        split_ifs at hj with hs
        · have : (⟨(R j).t, hs⟩ : Fin C.depth) = ⟨w.1.val - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [this] at hj; exact hj
        · exact absurd rfl hj
      · exact absurd rfl hj
    · intro w w' h ⟨ω, hw⟩ ⟨ω', hw'⟩
      have a1 : 1 ≤ w.1.val := by
        unfold Hf at hw
        obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hw
        split_ifs at hj with hc
        · omega
        · exact absurd rfl hj
      have a2 : 1 ≤ w'.1.val := by
        unfold Hf at hw'
        obtain ⟨j, _, hj⟩ := sum_ne_I _ _ hw'
        split_ifs at hj with hc
        · omega
        · exact absurd rfl hj
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext (by omega)) h.2
  have hZ : IsLocalStochastic μ (fun _ : Ω => (fun _ _ => Pauli.I : Fault C.depth V)) p := by
    refine (FTOneShotEnt.lemma_2_4_2 C.depth μ).1 F _ p hF measurable_const ?_
    intro ω w hw
    rw [mem_supp] at hw
    exact absurd rfl hw
  have h5 := (FTOneShotEnt.lemma_2_4_2 C.depth μ).2.2 5 (by norm_num)
    ![fun ω => Fout R (F ω), fun ω => Gf R (F ω), fun ω => Hf R (F ω),
      fun ω => measFlipNoise R (F ω), fun _ => (fun _ _ => Pauli.I : Fault C.depth V)]
    ![p, p, p, q, p] (fun i => by fin_cases i <;> simp [hp0, hq0])
    (fun i => by
      fin_cases i
      · exact hFout
      · exact hG
      · exact hH
      · exact hL
      · exact hZ)
  have hsum : (fun ω t v => ∑ i, (![fun ω => Fout R (F ω), fun ω => Gf R (F ω),
      fun ω => Hf R (F ω), fun ω => measFlipNoise R (F ω),
      fun _ => (fun _ _ => Pauli.I : Fault C.depth V)] : Fin 5 → Ω → Fault C.depth V) i ω t v) =
      fun ω => toFault (cutA R (InflK.extF (F ω)) m) := by
    funext ω t v
    rw [Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four, toFault]
    rw [cutA_decomp R hd (F ω) t v, pauliI_zero, add_zero]
  rw [hsum] at h5
  refine L512.ls_mono μ _ h5 ?_ ?_
  · apply mul_nonneg (by norm_num)
    exact le_trans (by positivity) (Finset.le_sup' (fun i : Fin 5 => (![p, p, p, q, p] i) ^ (1 / ((5 : ℕ) : ℝ)))
      (Finset.mem_univ 0))
  · have hM : 0 ≤ max p q := le_trans hp0 (le_max_left _ _)
    have hfin : ∀ i : Fin 5, (![p, p, p, q, p] i) ^ (1 / ((5 : ℕ) : ℝ)) ≤ (max p q) ^ (1 / 5 : ℝ) := by
      intro i
      have hi : 0 ≤ ![p, p, p, q, p] i ∧ ![p, p, p, q, p] i ≤ max p q := by
        fin_cases i <;> simp [hp0, hq0, le_max_left, le_max_right]
      have : ((5 : ℕ) : ℝ) = 5 := by norm_num
      rw [this]
      exact Real.rpow_le_rpow hi.1 hi.2 (by norm_num)
    calc ((5 : ℕ) : ℝ) * Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
          (fun i : Fin 5 => (![p, p, p, q, p] i) ^ (1 / ((5 : ℕ) : ℝ)))
        ≤ 5 * (max p q) ^ (1 / 5 : ℝ) := by
          push_cast
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sup'_le _ _ (fun i _ => hfin i)
      _ = _ := rfl
