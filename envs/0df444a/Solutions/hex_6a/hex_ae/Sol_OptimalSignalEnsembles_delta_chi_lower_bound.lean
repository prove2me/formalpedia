-- Prove2me | solution 1 for OptimalSignalEnsembles.delta_chi_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:07:13.738201+00:00
-- url     : https://prove2.me/submissions/3eb6c391-0d71-47d2-8d67-14dc8f8444ad

import Mathlib
import Definitions.hex_c1.hex_8a.Def_pme_quantum_basics
import Definitions.hex_38.hex_4c.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.hex_65.hex_b9.Def_OptimalSignalEnsembles_holevoChi

set_option linter.unusedSectionVars false
open ProjectiveMeasurementEquilibration OptimalSignalEnsembles
open scoped ComplexOrder
open Matrix

namespace OSEAux

variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

lemma avg_ker {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (v : d → ℂ)
    (hv : avgState p ρ *ᵥ v = 0) (k : Fin n) (hk : p k ≠ 0) : ρ k *ᵥ v = 0 := by
  have hpos : ∀ j, 0 ≤ (p j : ℂ) * (star v ⬝ᵥ (ρ j *ᵥ v)) := by
    intro j
    exact mul_nonneg (by exact_mod_cast hens.1 j) ((hens.2.2 j).1.dotProduct_mulVec_nonneg v)
  have hsum : ∑ j, (p j : ℂ) * (star v ⬝ᵥ (ρ j *ᵥ v)) = 0 := by
    have : star v ⬝ᵥ (avgState p ρ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [← this, avgState, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).1 hsum k (Finset.mem_univ _)
  have hpk : (p k : ℂ) ≠ 0 := by exact_mod_cast hk
  have : star v ⬝ᵥ (ρ k *ᵥ v) = 0 := (mul_eq_zero.1 h0).resolve_left hpk
  exact ((hens.2.2 k).1.dotProduct_mulVec_zero_iff v).1 this

lemma supp_avg {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (k : Fin n) (hk : p k ≠ 0) :
    SupportLE (ρ k) (avgState p ρ) := fun v hv => avg_ker hens v hv k hk

/-- the real-valued relative entropy expression -/
noncomputable def relR (ρ σ : Matrix d d ℂ) : ℝ := (ρ * (matrixLog ρ - matrixLog σ)).trace.re

lemma term_eq (p : ℝ) (ρ σ : Matrix d d ℂ) (h : p ≠ 0 → SupportLE ρ σ) :
    (p : EReal) * relEntropy ρ σ = ((p * relR ρ σ : ℝ) : EReal) := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [relEntropy, if_pos (h hp), EReal.coe_mul]; rfl

lemma coe_sum (f : Fin n → ℝ) : ((∑ k, f k : ℝ) : EReal) = ∑ k, (f k : EReal) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

lemma sum_top {f : Fin n → EReal} (hf : ∀ k, f k ≠ ⊥) (k : Fin n) (hk : f k = ⊤) :
    ∑ j, f j = ⊤ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk]
  apply EReal.top_add_of_ne_bot
  induction (Finset.univ.erase k) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hf a, ih⟩

lemma relEntropy_ne_bot (ρ σ : Matrix d d ℂ) : relEntropy ρ σ ≠ ⊥ := by
  unfold relEntropy; split_ifs <;> simp

lemma term_ne_bot {p : ℝ} (hp : 0 ≤ p) (ρ σ : Matrix d d ℂ) :
    (p : EReal) * relEntropy ρ σ ≠ ⊥ := by
  rcases hp.lt_or_eq with hp | hp
  · unfold relEntropy; split_ifs
    · exact (EReal.coe_mul _ _ ▸ EReal.coe_ne_bot _)
    · rw [EReal.coe_mul_top_of_pos hp]; simp
  · simp [← hp]

lemma trace_lin (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (L : Matrix d d ℂ) :
    ∑ k, p k * (ρ k * L).trace.re = (avgState p ρ * L).trace.re := by
  rw [avgState, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma sum_relR (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (σ : Matrix d d ℂ) :
    ∑ k, p k * relR (ρ k) σ =
      holevoChi p ρ + ((avgState p ρ * (matrixLog (avgState p ρ) - matrixLog σ)).trace.re) := by
  have e1 : ∀ k, p k * relR (ρ k) σ = p k * (ρ k * matrixLog (ρ k)).trace.re
      - p k * (ρ k * matrixLog σ).trace.re := by
    intro k; simp only [relR, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
  simp only [e1, Finset.sum_sub_distrib, trace_lin, holevoChi, vonNeumannEntropy,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

lemma f_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) :
    0 ≤ a * Real.log a - a * Real.log b - (a - b) ∧
      (a * Real.log a - a * Real.log b - (a - b) = 0 → a = b) := by
  rcases ha.lt_or_eq with ha | ha
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (hab ha.ne'))
    have key : a * Real.log a - a * Real.log b - (a - b) = a * ((b / a) - 1 - Real.log (b / a)) := by
      rw [Real.log_div hb'.ne' ha.ne']; field_simp; ring
    rw [key]
    constructor
    · exact mul_nonneg ha.le (by linarith [Real.log_le_sub_one_of_pos (div_pos hb' ha)])
    · intro h
      by_contra hne
      have h1 : b / a ≠ 1 := by
        intro h1; rw [div_eq_one_iff_eq ha.ne'] at h1; exact hne h1.symm
      have := Real.log_lt_sub_one_of_pos (div_pos hb' ha) h1
      have : 0 < a * ((b / a) - 1 - Real.log (b / a)) := mul_pos ha (by linarith)
      linarith
  · subst ha; simp; exact ⟨hb, fun h => h.symm⟩

lemma klein_core {d : Type} [Fintype d] (M : d → d → ℝ) (a b : d → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j = 1) (hcol : ∀ j, ∑ i, M i j = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hsum : ∑ i, a i = ∑ j, b j)
    (hsupp : ∀ i j, M i j ≠ 0 → a i ≠ 0 → b j ≠ 0) :
    0 ≤ ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) ∧
      (∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) = 0 →
        ∀ i j, M i j ≠ 0 → a i = b j) := by
  have hz : ∑ i, ∑ j, M i j * (a i - b j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => M i j * b j)]
    simp only [← Finset.sum_mul, hrow, hcol, one_mul, hsum, sub_self]
  have hS : ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) =
      ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) := by
    simp only [mul_sub _ (a _ * _ - _) (a _ - b _), Finset.sum_sub_distrib] at *
    rw [hz, sub_zero]
  have hterm : ∀ i j, 0 ≤ M i j * (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) := by
    intro i j
    by_cases h : M i j = 0
    · simp [h]
    · exact mul_nonneg (hM i j) (f_ge _ _ (ha i) (hb j) (hsupp i j h)).1
  rw [hS]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j, fun h0 i j hij => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)).1
    h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm i j)).1 h1 j (Finset.mem_univ _)
  exact (f_ge _ _ (ha i) (hb j) (hsupp i j hij)).2 ((mul_eq_zero.1 h2).resolve_left hij)
open scoped ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]

lemma spec_eq {A : Matrix d d ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Matrix d d ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma spec_self {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Matrix d d ℂ) := by
  have := spec_eq hA id
  rw [cfc_id ℝ A] at this
  simpa using this

lemma trace_diag_W (a c : d → ℝ) (W : Matrix d d ℂ) :
    (diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (c j : ℂ)) * star W).trace.re =
      ∑ i, ∑ j, Complex.normSq (W i j) * (a i * c j) := by
  have h1 : diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (c j : ℂ)) =
      Matrix.of (fun i j => (a i : ℂ) * W i j * c j) := by
    ext i j; simp [mul_diagonal, diagonal_mul]
  rw [h1]
  simp only [trace, diag, mul_apply, Matrix.star_apply, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma trace_conj (U : Matrix d d ℂ) (hU : star U * U = 1) (X : Matrix d d ℂ) :
    (U * X * star U).trace = X.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]


lemma klein (ρ σ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hs : SupportLE ρ σ) : 0 ≤ relR ρ σ ∧ (relR ρ σ = 0 → ρ = σ) := by
  set hA := hρ.1.1
  set hB := hσ.1.1
  set U : Matrix d d ℂ := (hA.eigenvectorUnitary : Matrix d d ℂ) with hUdef
  set V : Matrix d d ℂ := (hB.eigenvectorUnitary : Matrix d d ℂ) with hVdef
  set a := hA.eigenvalues
  set b := hB.eigenvalues
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self _
  have eρ : ρ = U * diagonal (fun i => (a i : ℂ)) * star U := spec_self hA
  have eσ : σ = V * diagonal (fun i => (b i : ℂ)) * star V := spec_self hB
  have eLρ : matrixLog ρ = U * diagonal (fun i => ((Real.log (a i) : ℝ) : ℂ)) * star U :=
    spec_eq hA Real.log
  have eLσ : matrixLog σ = V * diagonal (fun i => ((Real.log (b i) : ℝ) : ℂ)) * star V :=
    spec_eq hB Real.log
  set W := star U * V with hW
  have hWW : W * star W = 1 := by
    simp only [hW, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU1]
  have hWW' : star W * W = 1 := by
    simp only [hW, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hV1]
  set M : d → d → ℝ := fun i j => Complex.normSq (W i j) with hM
  have hrow : ∀ i, ∑ j, M i j = 1 := by
    intro i
    have := congrArg (fun X => (X i i).re) hWW
    simp only [mul_apply, Matrix.star_apply, one_apply_eq, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hM, Complex.normSq_apply, Complex.mul_re]
  have hcol : ∀ j, ∑ i, M i j = 1 := by
    intro j
    have := congrArg (fun X => (X j j).re) hWW'
    simp only [mul_apply, Matrix.star_apply, one_apply_eq, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hM, Complex.normSq_apply, Complex.mul_re]
  have ha : ∀ i, 0 ≤ a i := hρ.1.eigenvalues_nonneg
  have hb : ∀ i, 0 ≤ b i := hσ.1.eigenvalues_nonneg
  have hsa : ∑ i, a i = 1 := by
    have := hA.trace_eq_sum_eigenvalues
    rw [hρ.2] at this
    have := congrArg Complex.re this
    simpa using this.symm
  have hsb : ∑ i, b i = 1 := by
    have := hB.trace_eq_sum_eigenvalues
    rw [hσ.2] at this
    have := congrArg Complex.re this
    simpa using this.symm
  -- key matrix identities
  have hρV : ρ * V = U * diagonal (fun i => (a i : ℂ)) * W := by
    rw [eρ, hW]; simp only [Matrix.mul_assoc]
  have hσV : σ * V = V * diagonal (fun i => (b i : ℂ)) := by
    rw [eσ]; simp only [Matrix.mul_assoc]; rw [hV1, Matrix.mul_one]
  have hsupp : ∀ i j, M i j ≠ 0 → a i ≠ 0 → b j ≠ 0 := by
    intro i j hMij hai hbj
    apply hMij
    have hv : σ *ᵥ (V *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, hσV]
      funext k
      simp [mulVec, dotProduct, mul_diagonal, Pi.single_apply, hbj]
    have hρv := hs _ hv
    rw [Matrix.mulVec_mulVec, hρV] at hρv
    have h2 := congrArg (fun x => (star U *ᵥ x) i) hρv
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU1, Matrix.one_mul, mulVec_zero] at h2
    have h3 : (diagonal (fun i => (a i : ℂ)) * W) i j = 0 := by
      simpa [mulVec, dotProduct, Pi.single_apply] using h2
    rw [diagonal_mul] at h3
    have : W i j = 0 := (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hai)
    simp [hM, this]
  have hR : relR ρ σ = ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) := by
    have t1 : (ρ * matrixLog ρ).trace.re = ∑ i, a i * Real.log (a i) := by
      rw [eLρ, eρ]
      have : U * diagonal (fun i => (a i : ℂ)) * star U *
          (U * diagonal (fun i => ((Real.log (a i) : ℝ) : ℂ)) * star U) =
          U * (diagonal (fun i => ((a i * Real.log (a i) : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, ← Matrix.mul_assoc
          (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
      rw [this, trace_conj U hU1, trace_diagonal, Complex.re_sum]
      simp
    have t2 : (ρ * matrixLog σ).trace.re = ∑ i, ∑ j, M i j * (a i * Real.log (b j)) := by
      rw [← trace_diag_W, eLσ, eρ]
      rw [show U * diagonal (fun i => (a i : ℂ)) * star U *
          (V * diagonal (fun i => ((Real.log (b i) : ℝ) : ℂ)) * star V) =
          U * (diagonal (fun i => (a i : ℂ)) * star U *
          V * diagonal (fun i => ((Real.log (b i) : ℝ) : ℂ)) * star V) by
            simp only [Matrix.mul_assoc], trace_mul_comm U]
      congr 2
      simp only [hW, star_mul, star_star, Matrix.mul_assoc]
    rw [relR, Matrix.mul_sub, trace_sub, Complex.sub_re, t1, t2]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow, one_mul]
  have hk := klein_core M a b (fun i j => Complex.normSq_nonneg _) hrow hcol ha hb
    (by rw [hsa, hsb]) hsupp
  rw [hR]
  refine ⟨hk.1, fun h0 => ?_⟩
  have heq := hk.2 h0
  have hcomm : diagonal (fun i => (a i : ℂ)) * W = W * diagonal (fun i => (b i : ℂ)) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hz : W i j = 0
    · simp [hz]
    · have : M i j ≠ 0 := by simpa [hM] using hz
      rw [heq i j this]; ring
  have : ρ * V = σ * V := by
    rw [hρV, hσV, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hW, ← Matrix.mul_assoc, hU2,
      Matrix.one_mul]
  calc ρ = ρ * V * star V := by rw [Matrix.mul_assoc, hV2, Matrix.mul_one]
    _ = σ * V * star V := by rw [this]
    _ = σ := by rw [Matrix.mul_assoc, hV2, Matrix.mul_one]

lemma avg_density {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) : IsDensityMatrix (avgState p ρ) := by
  refine ⟨Matrix.posSemidef_sum _ fun k _ => (hens.2.2 k).1.smul (by exact_mod_cast hens.1 k), ?_⟩
  rw [avgState, Matrix.trace_sum]
  simp only [Matrix.trace_smul, (hens.2.2 _).2, smul_eq_mul, mul_one]
  exact_mod_cast hens.2.1

lemma relEntropy_nonneg (ρ σ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    0 ≤ relEntropy ρ σ := by
  unfold relEntropy
  split_ifs with h
  · exact_mod_cast (klein ρ σ hρ hσ h).1
  · exact le_top

lemma relEntropy_eq_zero_iff (ρ σ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) : relEntropy ρ σ = 0 ↔ ρ = σ := by
  constructor
  · intro h
    unfold relEntropy at h
    split_ifs at h with hs
    · exact (klein ρ σ hρ hσ hs).2 (by exact_mod_cast h)
    · exact absurd h (by simp)
  · rintro rfl
    rw [relEntropy, if_pos (show SupportLE ρ ρ from fun v hv => hv), sub_self, Matrix.mul_zero]; simp

theorem donald {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (σ : Matrix d d ℂ) :
    ∑ k, (p k : EReal) * relEntropy (ρ k) σ =
      (holevoChi p ρ : EReal) + relEntropy (avgState p ρ) σ := by
  by_cases hs : SupportLE (avgState p ρ) σ
  · have : ∀ k, (p k : EReal) * relEntropy (ρ k) σ = ((p k * relR (ρ k) σ : ℝ) : EReal) :=
      fun k => term_eq _ _ _ (fun hk v hv => avg_ker hens v (hs v hv) k hk)
    rw [Finset.sum_congr rfl (fun k _ => this k), ← coe_sum, sum_relR, relEntropy, if_pos hs,
      EReal.coe_add]
  · rw [relEntropy, if_neg hs, EReal.coe_add_top]
    obtain ⟨v, hv1, hv2⟩ : ∃ v, σ *ᵥ v = 0 ∧ avgState p ρ *ᵥ v ≠ 0 := by
      by_contra h; push Not at h; exact hs h
    obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 ∧ ρ k *ᵥ v ≠ 0 := by
      by_contra h; push Not at h
      apply hv2
      rw [avgState, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : p j = 0
      · simp [hj]
      · rw [Matrix.smul_mulVec, h j hj, smul_zero]
    refine sum_top (fun j => term_ne_bot (hens.1 j) _ _) k ?_
    have hpk : 0 < p k := lt_of_le_of_ne (hens.1 k) (Ne.symm hk.1)
    have hns : ¬ SupportLE (ρ k) σ := fun h => hk.2 (h v hv1)
    rw [relEntropy, if_neg hns, EReal.coe_mul_top_of_pos hpk]

lemma chi_le {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (σ : Matrix d d ℂ) (hσ : IsDensityMatrix σ) :
    (holevoChi p ρ : EReal) ≤ ∑ k, (p k : EReal) * relEntropy (ρ k) σ ∧
      ((holevoChi p ρ : EReal) = ∑ k, (p k : EReal) * relEntropy (ρ k) σ ↔
        σ = avgState p ρ) := by
  rw [donald hens σ]
  have h0 := relEntropy_nonneg _ _ (avg_density hens) hσ
  refine ⟨le_add_of_nonneg_right h0, ?_⟩
  rw [eq_comm (a := σ), ← relEntropy_eq_zero_iff _ _ (avg_density hens) hσ]
  constructor
  · intro h
    have hne : relEntropy (avgState p ρ) σ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at h; exact EReal.coe_ne_top _ h
    lift relEntropy (avgState p ρ) σ to ℝ using ⟨hne, relEntropy_ne_bot _ _⟩ with r
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    exact_mod_cast (by linarith : r = 0)
  · intro h; rw [h, add_zero]

end OSEAux

open OSEAux

namespace OSEAux2
open OSEAux
variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

lemma supp_mix (A B : Matrix d d ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (c t : ℝ)
    (hc : 0 < c) (ht : 0 ≤ t) : SupportLE A ((c : ℂ) • A + (t : ℂ) • B) := by
  intro v hv
  have h0 : star v ⬝ᵥ (((c : ℂ) • A + (t : ℂ) • B) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
  have h1 : 0 ≤ (c : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) :=
    mul_nonneg (by exact_mod_cast hc.le) (hA.dotProduct_mulVec_nonneg v)
  have h2 : 0 ≤ (t : ℂ) * (star v ⬝ᵥ (B *ᵥ v)) :=
    mul_nonneg (by exact_mod_cast ht) (hB.dotProduct_mulVec_nonneg v)
  have h3 : (c : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) = 0 := le_antisymm (by
    calc _ = -((t : ℂ) * (star v ⬝ᵥ (B *ᵥ v))) := eq_neg_of_add_eq_zero_left h0
      _ ≤ 0 := neg_nonpos.2 h2) h1
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  exact (hA.dotProduct_mulVec_zero_iff v).1 ((mul_eq_zero.1 h3).resolve_left hc')

lemma chi_real (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) :
    holevoChi p ρ = ∑ k, p k * relR (ρ k) (avgState p ρ) := by
  rw [sum_relR]; simp

end OSEAux2
open OSEAux2

theorem solution {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}
    (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ)
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsDensityMatrix ρ₀) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (η : EReal) * (relEntropy ρ₀ (((1 - η : ℝ) : ℂ) • avgState p ρ + ((η : ℝ) : ℂ) • ρ₀) -
        (holevoChi p ρ : EReal)) ≤
      ((holevoChi (Fin.cons η (fun k => (1 - η) * p k) : Fin (n + 1) → ℝ)
          (Fin.cons ρ₀ ρ : Fin (n + 1) → Matrix d d ℂ) - holevoChi p ρ : ℝ) : EReal) := by
  set p' : Fin (n + 1) → ℝ := Fin.cons η (fun k => (1 - η) * p k) with hp'
  set ρ' : Fin (n + 1) → Matrix d d ℂ := Fin.cons ρ₀ ρ with hρ'
  set σ' := ((1 - η : ℝ) : ℂ) • avgState p ρ + ((η : ℝ) : ℂ) • ρ₀ with hσ'
  have havg : avgState p' ρ' = σ' := by
    rw [avgState, Fin.sum_univ_succ, hσ', avgState, Finset.smul_sum, add_comm]
    simp only [hp', hρ', Fin.cons_zero, Fin.cons_succ, smul_smul]
    push_cast; rfl
  have hens' : IsEnsemble {σ | IsDensityMatrix σ} p' ρ' := by
    refine ⟨fun k => ?_, ?_, fun k => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) k
      · simpa [hp'] using hη
      · simpa [hp'] using mul_nonneg (sub_nonneg.2 hη1) (hens.1 j)
    · rw [Fin.sum_univ_succ]
      simp only [hp', Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hens.2.1]
      ring
    · refine Fin.cases ?_ (fun j => ?_) k
      · simpa [hρ'] using hρ₀
      · simpa [hρ'] using hens.2.2 j
  have hχ' : holevoChi p' ρ' = η * relR ρ₀ σ' + (1 - η) * ∑ k, p k * relR (ρ k) σ' := by
    rw [chi_real, Fin.sum_univ_succ, havg, Finset.mul_sum]
    simp only [hp', hρ', Fin.cons_zero, Fin.cons_succ, mul_assoc]
  have hsum := sum_relR p ρ σ'
  have hR : 0 ≤ (1 - η) * relR (avgState p ρ) σ' := by
    rcases (sub_nonneg.2 hη1).lt_or_eq with h | h
    · refine mul_nonneg h.le (klein _ _ (avg_density hens) ?_ ?_).1
      · rw [← havg]; exact avg_density hens'
      · exact supp_mix _ _ (avg_density hens).1 hρ₀.1 _ _ h hη
    · rw [← h, zero_mul]
  rcases hη.lt_or_eq with hη0 | hη0
  · have hs0 : SupportLE ρ₀ σ' := by
      rw [hσ', add_comm]; exact supp_mix _ _ hρ₀.1 (avg_density hens).1 _ _ hη0 (by linarith)
    rw [relEntropy, if_pos hs0, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    change η * (relR ρ₀ σ' - holevoChi p ρ) ≤ holevoChi p' ρ' - holevoChi p ρ
    rw [hχ', hsum]
    unfold relR at *
    nlinarith
  · subst hη0
    rw [EReal.coe_zero, zero_mul, EReal.coe_nonneg, sub_nonneg, hχ', hsum]
    unfold relR at *
    nlinarith
