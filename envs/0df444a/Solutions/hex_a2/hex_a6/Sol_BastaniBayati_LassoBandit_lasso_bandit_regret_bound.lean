-- Prove2me | solution 1 for BastaniBayati.LassoBandit.lasso_bandit_regret_bound
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:49:25.460905+00:00
-- url     : https://prove2.me/submissions/0e03cb8c-abfa-461e-91b1-6765fd9c96ff

import Mathlib
import Definitions.hex_f8.hex_61.Def_BastaniBayati_LassoBandit_Basic
import Definitions.hex_5c.hex_1e.Def_BastaniBayati_LassoBandit_Model
import Definitions.hex_96.hex_ff.Def_BastaniBayati_LassoBandit_Constants
import Definitions.hex_6d.hex_bd.Def_BastaniBayati_LassoBandit_Algorithm

-- ===== Setup =====

/-! Concrete counterexample objects for the disproof of
`BastaniBayati.LassoBandit.lasso_bandit_regret_bound`.

d = 3, K = 2. Covariates i.i.d. uniform on {xp, xm}, xp = (1, δ, 0), xm = (-1, δ, 0), δ = 10⁻¹².
Arm 0: β₀ = (1, 0, 0) (optimal everywhere). Arm 1: β₁ = (3, -5·10¹², 0) (suboptimal everywhere:
rewards -2 at xp, -8 at xm). Noise ≡ 0. -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit

noncomputable def δ0 : ℝ := 1 / 10 ^ 12

noncomputable def xp : Fin 3 → ℝ := ![1, δ0, 0]
noncomputable def xm : Fin 3 → ℝ := ![-1, δ0, 0]

/-- covariate attached to a coin value -/
noncomputable def pt (b : Bool) : Fin 3 → ℝ := if b then xp else xm

noncomputable def βc : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![3, -5 * 10 ^ 12, 0]]

def 𝒳c : Set (Fin 3 → ℝ) := {xp, xm}

/-- fair coin -/
noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

abbrev Ωc := ℕ → Bool

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

noncomputable def Pc : Measure Ωc := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure Pc := by unfold Pc; infer_instance

noncomputable def Xc (t : ℕ) (ω : Ωc) : Fin 3 → ℝ := pt (ω t)

def εc : Fin 2 → ℕ → Ωc → ℝ := fun _ _ _ => 0

noncomputable def PXc : Measure (Fin 3 → ℝ) := coin.map pt

/-- the ℓ₁ bound `b` of Assumption 1 -/
noncomputable def bc : ℝ := 6 * 10 ^ 12

/-- The concrete tie-breaking rule for two arms. -/
noncomputable def tbc : ArgmaxRule 2 := fun s S =>
  by classical exact if (0 : Fin 2) ∈ S ∧ ((1 : Fin 2) ∉ S ∨ s 1 ≤ s 0) then 0 else 1

end BBDis


-- ===== Model =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit

theorem model_pt_measurable : Measurable pt := measurable_of_countable _

theorem model_coord_iIndep : iIndepFun (fun (i : ℕ) (ω : Ωc) => ω i) Pc := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  have h1 : (fun (ω : Ωc) (i : ℕ) => ω i) = id := rfl
  rw [h1, Measure.map_id]
  unfold Pc
  congr 1
  funext i
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => coin) i).map_eq).symm

theorem model_const_iIndep {ι : Type*} (c : ℝ) :
    iIndepFun (fun (_ : ι) (_ : Ωc) => c) Pc := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_const)]
  simp only [Measure.map_const, measure_univ, one_smul]
  rw [Measure.infinitePi_dirac]

theorem model : IsCovariateNoiseModel Pc 𝒳c PXc Xc εc 1 := by
  refine
    { measurableSet_domain := ?_
      measurable_X := ?_
      measurable_ε := ?_
      mem_domain := ?_
      law_X := ?_
      iIndep_X := ?_
      iIndep_ε := ?_
      indep_X_ε := ?_
      subgaussian := ?_ }
  · unfold 𝒳c
    exact (Set.toFinite _).measurableSet
  · intro t _
    exact model_pt_measurable.comp (measurable_pi_apply t)
  · intro i t _
    exact measurable_const
  · intro t _ ω
    unfold Xc pt 𝒳c
    by_cases h : ω t <;> simp [h]
  · intro t _
    have : Xc t = pt ∘ (fun ω : Ωc => ω t) := rfl
    rw [this, ← Measure.map_map model_pt_measurable (measurable_pi_apply t)]
    unfold Pc PXc
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => coin) t).map_eq]
  · have h := (model_coord_iIndep.precomp (g := fun t : ℕ => t + 1)
      (fun a b hab => by simpa using hab)).comp (fun _ => pt) (fun _ => model_pt_measurable)
    exact h
  · exact model_const_iIndep 0
  · exact indepFun_const_right (fun ω (t : ℕ) => Xc (t + 1) ω) (fun _ : Fin 2 × ℕ => (0:ℝ))
  · intro i t _
    refine ⟨fun s => ?_, fun s => ?_⟩
    · simp [εc]
    · simp only [εc, mgf, mul_zero, Real.exp_zero, integral_const,
        smul_eq_mul, mul_one]
      simp
      positivity

end BBDis


-- ===== Assume =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit
open Classical

theorem assume_xp_ne_xm : xp ≠ xm := by
  intro h
  have := congrFun h 0
  simp [xp, xm] at this
  norm_num at this

theorem assume_pt_emb : MeasurableEmbedding pt where
  injective := by
    intro a b hab
    cases a <;> cases b <;> simp_all [pt, assume_xp_ne_xm, assume_xp_ne_xm.symm]
  measurable := measurable_of_countable _
  measurableSet_image' := fun s _ => (Set.toFinite (pt '' s)).measurableSet

theorem assume_coin_apply (s : Set Bool) :
    coin s = (if true ∈ s then 1 / 2 else 0) + (if false ∈ s then 1 / 2 else 0) := by
  unfold coin
  rw [PMF.toMeasure_apply_fintype, Fintype.sum_bool]
  simp only [Set.indicator, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

theorem assume_PX_apply (S : Set (Fin 3 → ℝ)) :
    PXc S = (if xp ∈ S then 1 / 2 else 0) + (if xm ∈ S then 1 / 2 else 0) := by
  unfold PXc
  rw [assume_pt_emb.map_apply, assume_coin_apply]
  simp [pt]

theorem assume_integral (f : (Fin 3 → ℝ) → ℝ) : ∫ x, f x ∂PXc = (f xp + f xm) / 2 := by
  unfold PXc
  rw [assume_pt_emb.integral_map, integral_fintype (Integrable.of_finite)]
  simp only [Fintype.sum_bool, smul_eq_mul, Measure.real]
  rw [assume_coin_apply, assume_coin_apply]
  simp [pt]
  ring

theorem assume_dot_xp (v : Fin 3 → ℝ) : xp ⬝ᵥ v = v 0 + δ0 * v 1 := by
  simp [xp, dotProduct, Fin.sum_univ_three]

theorem assume_dot_xm (v : Fin 3 → ℝ) : xm ⬝ᵥ v = -v 0 + δ0 * v 1 := by
  simp [xm, dotProduct, Fin.sum_univ_three]

theorem assume_δ0_mul : δ0 * (5 * 10 ^ 12) = 5 := by
  unfold δ0; norm_num

instance assume_PX_prob : IsProbabilityMeasure PXc := by
  unfold PXc; exact Measure.isProbabilityMeasure_map (measurable_of_countable pt).aemeasurable

theorem assume_xp_β0 : xp ⬝ᵥ βc 0 = 1 := by
  rw [assume_dot_xp]; simp [βc]

theorem assume_xm_β0 : xm ⬝ᵥ βc 0 = -1 := by
  rw [assume_dot_xm]; simp [βc]

theorem assume_xp_β1 : xp ⬝ᵥ βc 1 = -2 := by
  rw [assume_dot_xp]; simp [βc, assume_δ0_mul]; norm_num

theorem assume_xm_β1 : xm ⬝ᵥ βc 1 = -8 := by
  rw [assume_dot_xm]; simp [βc, assume_δ0_mul]; norm_num

instance assume_unique0 : Unique {j : Fin 2 // j ≠ 0} where
  default := ⟨1, by decide⟩
  uniq := by
    rintro ⟨j, hj⟩
    apply Subtype.ext
    fin_cases j
    · exact absurd rfl hj
    · rfl

instance assume_unique1 : Unique {j : Fin 2 // j ≠ 1} where
  default := ⟨0, by decide⟩
  uniq := by
    rintro ⟨j, hj⟩
    apply Subtype.ext
    fin_cases j
    · rfl
    · exact absurd rfl hj

theorem assume_maxOther0 (x : Fin 3 → ℝ) : maxOther βc x 0 = x ⬝ᵥ βc 1 := by
  unfold maxOther
  rw [ciSup_unique]
  rfl

theorem assume_maxOther1 (x : Fin 3 → ℝ) : maxOther βc x 1 = x ⬝ᵥ βc 0 := by
  unfold maxOther
  rw [ciSup_unique]
  rfl

theorem assume_optRegion : optRegion 𝒳c βc 1 0 = 𝒳c := by
  ext x
  simp only [optRegion, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hx
  rw [assume_maxOther0]
  rcases hx with rfl | rfl
  · rw [assume_xp_β0, assume_xp_β1]; norm_num
  · rw [assume_xm_β0, assume_xm_β1]; norm_num

theorem assume_PX_𝒳c : PXc 𝒳c = 1 := by
  rw [assume_PX_apply]
  simp [𝒳c, ENNReal.inv_two_add_inv_two]

theorem A1 : ParameterSet 𝒳c βc 1 bc := by
  refine ⟨one_pos, by unfold bc; norm_num, ?_, ?_⟩
  · intro x hx
    have hδ : δ0 ≤ 1 := by unfold δ0; norm_num
    have hδ0 : 0 ≤ δ0 := by unfold δ0; norm_num
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rcases hx with rfl | rfl <;> fin_cases i <;>
      simp [xp, xm, abs_of_nonneg hδ0, hδ]
  · intro i
    fin_cases i
    · simp [l1Norm, βc, Fin.sum_univ_three, bc]; norm_num
    · simp [l1Norm, βc, Fin.sum_univ_three, bc]; norm_num

theorem A2 : MarginCondition PXc βc 1 := by
  refine ⟨one_pos, ?_⟩
  intro i j hij κ hκ
  rw [one_mul]
  by_cases h3 : 3 ≤ κ
  · calc PXc _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal κ := by rw [ENNReal.one_le_ofReal]; linarith
  · push Not at h3
    have hp : |xp ⬝ᵥ (βc i - βc j)| = 3 := by
      rw [dotProduct_sub, assume_dot_xp, assume_dot_xp]
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [βc, assume_δ0_mul] <;> norm_num
    have hm : |xm ⬝ᵥ (βc i - βc j)| = 7 := by
      rw [dotProduct_sub, assume_dot_xm, assume_dot_xm]
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [βc, assume_δ0_mul] <;> norm_num
    rw [assume_PX_apply]
    have h1 : xp ∉ {x : Fin 3 → ℝ | 0 < |x ⬝ᵥ (βc i - βc j)| ∧ |x ⬝ᵥ (βc i - βc j)| ≤ κ} := by
      simp only [Set.mem_ofPred_eq, hp]; intro h; linarith [h.2]
    have h2 : xm ∉ {x : Fin 3 → ℝ | 0 < |x ⬝ᵥ (βc i - βc j)| ∧ |x ⬝ᵥ (βc i - βc j)| ≤ κ} := by
      simp only [Set.mem_ofPred_eq, hm]; intro h; linarith [h.2]
    rw [if_neg h1, if_neg h2]
    simp

theorem A3 : ArmOptimality 𝒳c PXc βc {0} {1} 1 1 := by
  refine ⟨one_pos, one_pos, by decide, by decide, ?_, ?_⟩
  · intro i hi x hx
    simp only [Finset.mem_singleton] at hi
    subst hi
    rw [assume_maxOther1]
    rcases hx with rfl | rfl
    · rw [assume_xp_β0, assume_xp_β1]; norm_num
    · rw [assume_xm_β0, assume_xm_β1]; norm_num
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    rw [assume_optRegion, assume_PX_𝒳c]
    simp

theorem assume_restrict : PXc.restrict 𝒳c = PXc := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff, assume_PX_apply]
  simp [𝒳c]

theorem assume_condSecond (a b : Fin 3) :
    condSecondMoment PXc (optRegion 𝒳c βc 1 0) a b = (xp a * xp b + xm a * xm b) / 2 := by
  unfold condSecondMoment
  rw [assume_optRegion, assume_restrict, assume_integral, assume_PX_𝒳c]
  simp

theorem assume_supp0 : supp (βc 0) = {0} := by
  ext j
  fin_cases j <;> simp [supp, βc]

theorem assume_supp1 : supp (βc 1) = {0, 1} := by
  ext j
  fin_cases j <;> simp [supp, βc]

theorem A4 : CompatibilityAssumption 𝒳c PXc βc {0} 1 1 := by
  refine ⟨one_pos, ?_⟩
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  have hM : condSecondMoment PXc (optRegion 𝒳c βc 1 0) =
      Matrix.diagonal ![1, δ0 ^ 2, 0] := by
    ext a b
    rw [assume_condSecond]
    fin_cases a <;> fin_cases b <;> simp [xp, xm, Matrix.diagonal] <;> ring
  rw [hM, assume_supp0]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp <;> positivity
  · intro v _
    have hl : l1Norm (restrictTo ({0} : Finset (Fin 3)) v) = |v 0| := by
      simp [l1Norm, restrictTo, Fin.sum_univ_three]
    rw [hl]
    have hq : v ⬝ᵥ (Matrix.diagonal ![1, δ0 ^ 2, 0]).mulVec v = v 0 ^ 2 + δ0 ^ 2 * v 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
      ring
    rw [hq]
    simp only [Finset.card_singleton, Nat.cast_one, one_pow, div_one, one_mul, sq_abs]
    nlinarith [sq_nonneg (δ0 * v 1)]

theorem sparsity_βc : sparsity βc = 2 := by
  unfold sparsity
  have : (Finset.univ.sup fun i : Fin 2 => (supp (βc i)).card) = 2 := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp [assume_supp0, assume_supp1]
  rw [this]
  rfl

end BBDis


-- ===== Lasso =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit

lemma lasso_sum_split (n : ℕ) (c : Fin n → Bool) (f : (Fin 3 → ℝ) → ℝ) :
    ∑ k, f (pt (c k)) = ((univ.filter (fun k => c k = true)).card : ℝ) * f xp +
      ((univ.filter (fun k => ¬ c k = true)).card : ℝ) * f xm := by
  have : ∀ k, f (pt (c k)) = if c k = true then f xp else f xm := by
    intro k; cases c k <;> simp [pt]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_ite]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma lasso_card_split (n : ℕ) (c : Fin n → Bool) :
    ((univ.filter (fun k => c k = true)).card : ℝ) +
      ((univ.filter (fun k => ¬ c k = true)).card : ℝ) = n := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun k => c k = true)
  simp only [card_univ, Fintype.card_fin] at this
  exact_mod_cast this

lemma lasso_xp_dot (v : Fin 3 → ℝ) : xp ⬝ᵥ v = v 0 + δ0 * v 1 := by
  simp [xp, dotProduct, Fin.sum_univ_three]

lemma lasso_xm_dot (v : Fin 3 → ℝ) : xm ⬝ᵥ v = -v 0 + δ0 * v 1 := by
  simp [xm, dotProduct, Fin.sum_univ_three]

lemma lasso_l1 (v : Fin 3 → ℝ) : l1Norm v = |v 0| + |v 1| + |v 2| := by
  simp [l1Norm, Fin.sum_univ_three]

lemma lasso_δ0_pos : 0 < δ0 := by norm_num [δ0]
lemma lasso_δ0_le : δ0 ≤ 1 := by norm_num [δ0]

/-- The core real-number estimate. -/
lemma lasso_core (np nm lam yp ym b0 b1 b2 a Y2 : ℝ) (hnp : 0 ≤ np) (hnm : 0 ≤ nm)
    (hn : 0 < np + nm) (hlam : 0 < lam)
    (H : ∀ a' : ℝ, (np * (yp - (b0 + δ0 * b1)) ^ 2 + nm * (ym - (-b0 + δ0 * b1)) ^ 2) / (np + nm)
        + lam * (|b0| + |b1| + |b2|) ≤ (np * (yp - a') ^ 2 + nm * (ym - -a') ^ 2) / (np + nm)
        + lam * |a'|)
    (ha : (np + nm) * a = np * yp - nm * ym) (hY : yp ^ 2 ≤ Y2) (hY' : ym ^ 2 ≤ Y2) :
    (b0 + δ0 * b1 - a) ^ 2 ≤ lam * |a| + 4 * δ0 * (Y2 / lam) * (|ym| + Y2 / lam) := by
  set n := np + nm with hndef
  set p := b0 + δ0 * b1 with hp
  have hδ := lasso_δ0_pos
  have hδ1 := lasso_δ0_le
  have clear : ∀ a' : ℝ, np * (yp - p) ^ 2 + nm * (ym - (-b0 + δ0 * b1)) ^ 2
      + n * (lam * (|b0| + |b1| + |b2|)) ≤ np * (yp - a') ^ 2 + nm * (ym - -a') ^ 2
      + n * (lam * |a'|) := by
    intro a'
    have h := H a'
    rw [div_add' _ _ _ hn.ne', div_add' _ _ _ hn.ne', div_le_div_iff_of_pos_right hn] at h
    linarith
  have hb2 : 0 ≤ |b2| := abs_nonneg _
  -- step 1
  set Bb := |b0| + |b1| with hBbdef
  have hB0 : 0 ≤ Bb := by positivity
  have hBb : Bb ≤ Y2 / lam := by
    have h0 := clear 0
    simp only [neg_zero, sub_zero, abs_zero, mul_zero, add_zero] at h0
    have h1 : np * yp ^ 2 + nm * ym ^ 2 ≤ n * Y2 := by
      have := mul_le_mul_of_nonneg_left hY hnp
      have := mul_le_mul_of_nonneg_left hY' hnm
      linarith
    have h2 : n * (lam * Bb) ≤ n * Y2 := by
      have := mul_nonneg hn.le (mul_nonneg hlam.le hb2)
      nlinarith [sq_nonneg (yp - p), sq_nonneg (ym - (-b0 + δ0 * b1)), mul_nonneg hnp (sq_nonneg (yp - p)),
        mul_nonneg hnm (sq_nonneg (ym - (-b0 + δ0 * b1)))]
    have h3 : lam * Bb ≤ Y2 := le_of_mul_le_mul_left h2 hn
    rw [le_div_iff₀ hlam]; linarith
  -- step 2
  have ha' := clear a
  have hid : np * (yp - p) ^ 2 + nm * (ym + p) ^ 2 =
      np * (yp - a) ^ 2 + nm * (ym - -a) ^ 2 + n * (p - a) ^ 2 := by
    linear_combination (2 * (p - a)) * ha
  set e := 2 * δ0 * b1 with he
  have hq : ym - (-b0 + δ0 * b1) = (ym + p) - e := by rw [hp, he]; ring
  have hsq : nm * (ym - (-b0 + δ0 * b1)) ^ 2 ≥ nm * (ym + p) ^ 2 - 2 * nm * (e * (ym + p)) := by
    rw [hq]; nlinarith [mul_nonneg hnm (sq_nonneg e)]
  have hlamB : 0 ≤ n * (lam * (|b0| + |b1| + |b2|)) := by positivity
  have hmain : n * (p - a) ^ 2 ≤ n * (lam * |a|) + 2 * nm * (e * (ym + p)) := by linarith
  have habs_e : |e| ≤ 2 * δ0 * Bb := by
    rw [he, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * δ0)]
    have : |b1| ≤ Bb := by rw [hBbdef]; linarith [abs_nonneg b0]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have habs_p : |ym + p| ≤ |ym| + Bb := by
    have h1 : |p| ≤ Bb := by
      rw [hp]
      calc |b0 + δ0 * b1| ≤ |b0| + |δ0 * b1| := abs_add_le _ _
        _ = |b0| + δ0 * |b1| := by rw [abs_mul, abs_of_pos hδ]
        _ ≤ |b0| + |b1| := by nlinarith [abs_nonneg b1]
    calc |ym + p| ≤ |ym| + |p| := abs_add_le _ _
      _ ≤ |ym| + Bb := by linarith
  have hep : e * (ym + p) ≤ (2 * δ0 * Bb) * (|ym| + Bb) := by
    calc e * (ym + p) ≤ |e * (ym + p)| := le_abs_self _
      _ = |e| * |ym + p| := abs_mul _ _
      _ ≤ (2 * δ0 * Bb) * (|ym| + Bb) :=
        mul_le_mul habs_e habs_p (abs_nonneg _) (by positivity)
  have hX : 0 ≤ (2 * δ0 * Bb) * (|ym| + Bb) := by positivity
  have hnm_le : nm ≤ n := by rw [hndef]; linarith
  have h2 : 2 * nm * (e * (ym + p)) ≤ n * (4 * δ0 * Bb * (|ym| + Bb)) := by
    have h5 : nm * (e * (ym + p)) ≤ nm * ((2 * δ0 * Bb) * (|ym| + Bb)) :=
      mul_le_mul_of_nonneg_left hep hnm
    have h6 : nm * ((2 * δ0 * Bb) * (|ym| + Bb)) ≤ n * ((2 * δ0 * Bb) * (|ym| + Bb)) :=
      mul_le_mul_of_nonneg_right hnm_le hX
    have e1 : 2 * nm * (e * (ym + p)) = 2 * (nm * (e * (ym + p))) := by ring
    have e2 : n * (4 * δ0 * Bb * (|ym| + Bb)) = 2 * (n * ((2 * δ0 * Bb) * (|ym| + Bb))) := by ring
    rw [e1, e2]; linarith
  have h3 : (p - a) ^ 2 ≤ lam * |a| + 4 * δ0 * Bb * (|ym| + Bb) := by
    have : n * (p - a) ^ 2 ≤ n * (lam * |a| + 4 * δ0 * Bb * (|ym| + Bb)) := by
      rw [mul_add]; linarith
    exact le_of_mul_le_mul_left this hn
  have h4 : 4 * δ0 * Bb * (|ym| + Bb) ≤ 4 * δ0 * (Y2 / lam) * (|ym| + Y2 / lam) := by
    have hYl : 0 ≤ Y2 / lam := hB0.trans hBb
    have h7 := mul_le_mul hBb (by linarith : |ym| + Bb ≤ |ym| + Y2 / lam)
      (add_nonneg (abs_nonneg _) hB0) hYl
    calc 4 * δ0 * Bb * (|ym| + Bb) = (4 * δ0) * (Bb * (|ym| + Bb)) := by ring
      _ ≤ (4 * δ0) * ((Y2 / lam) * (|ym| + Y2 / lam)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 4 * δ0 * (Y2 / lam) * (|ym| + Y2 / lam) := by ring
  linarith

/-- Reduce the minimizer hypothesis to the real-number form used by `lasso_core`. -/
lemma lasso_H (n : ℕ) (c : Fin n → Bool) (i : Fin 2) (lam yp ym : ℝ) (b : Fin 3 → ℝ)
    (hyp : xp ⬝ᵥ βc i = yp) (hym : xm ⬝ᵥ βc i = ym)
    (hb : IsLassoMinimizer (fun k => pt (c k)) (fun k => pt (c k) ⬝ᵥ βc i) lam b) (a' : ℝ) :
    (((univ.filter (fun k => c k = true)).card : ℝ) * (yp - (b 0 + δ0 * b 1)) ^ 2 +
      ((univ.filter (fun k => ¬ c k = true)).card : ℝ) * (ym - (-b 0 + δ0 * b 1)) ^ 2) /
        (((univ.filter (fun k => c k = true)).card : ℝ) +
          ((univ.filter (fun k => ¬ c k = true)).card : ℝ))
      + lam * (|b 0| + |b 1| + |b 2|) ≤
    (((univ.filter (fun k => c k = true)).card : ℝ) * (yp - a') ^ 2 +
      ((univ.filter (fun k => ¬ c k = true)).card : ℝ) * (ym - -a') ^ 2) /
        (((univ.filter (fun k => c k = true)).card : ℝ) +
          ((univ.filter (fun k => ¬ c k = true)).card : ℝ))
      + lam * |a'| := by
  have h := hb ![a', 0, 0]
  unfold lassoObjective at h
  rw [lasso_sum_split n c (fun x => (x ⬝ᵥ βc i - x ⬝ᵥ b) ^ 2),
    lasso_sum_split n c (fun x => (x ⬝ᵥ βc i - x ⬝ᵥ ![a', 0, 0]) ^ 2)] at h
  simp only [hyp, hym] at h
  rw [lasso_xp_dot ![a', 0, 0], lasso_xm_dot ![a', 0, 0], lasso_l1 ![a', 0, 0], lasso_xp_dot b,
    lasso_xm_dot b, lasso_l1 b, Fintype.card_fin, ← lasso_card_split n c] at h
  have e1 : (![a', 0, 0] : Fin 3 → ℝ) 0 = a' := rfl
  have e2 : (![a', 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
  have e3 : (![a', 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  rw [e1, e2, e3] at h
  simp only [mul_zero, add_zero, abs_zero] at h
  exact h

lemma lasso_βc0_xp : xp ⬝ᵥ βc 0 = 1 := by rw [lasso_xp_dot]; simp [βc]
lemma lasso_βc0_xm : xm ⬝ᵥ βc 0 = -1 := by rw [lasso_xm_dot]; simp [βc]
lemma lasso_βc1_xp : xp ⬝ᵥ βc 1 = -2 := by rw [lasso_xp_dot]; norm_num [βc, δ0]
lemma lasso_βc1_xm : xm ⬝ᵥ βc 1 = -8 := by rw [lasso_xm_dot]; norm_num [βc, δ0]

theorem lasso_arm0_pred (n : ℕ) (hn : 1 ≤ n) (c : Fin n → Bool) (b : Fin 3 → ℝ)
    (hb : IsLassoMinimizer (fun k => pt (c k)) (fun k => pt (c k) ⬝ᵥ βc 0) (1 / 128) b) :
    xp ⬝ᵥ b ≤ 11 / 10 := by
  have H := lasso_H n c 0 (1 / 128) 1 (-1) b lasso_βc0_xp lasso_βc0_xm hb
  set np := ((univ.filter (fun k => c k = true)).card : ℝ)
  set nm := ((univ.filter (fun k => ¬ c k = true)).card : ℝ)
  have hsum : np + nm = n := lasso_card_split n c
  have hn' : (0 : ℝ) < np + nm := by rw [hsum]; exact_mod_cast hn
  have hcore := lasso_core np nm (1 / 128) 1 (-1) (b 0) (b 1) (b 2) 1 1 (by positivity)
    (by positivity) hn' (by norm_num) H (by ring) (by norm_num) (by norm_num)
  rw [lasso_xp_dot]
  have hδ : δ0 = 1 / 10 ^ 12 := rfl
  rw [hδ] at hcore ⊢
  norm_num at hcore
  nlinarith [hcore]

theorem lasso_arm1_pred (n : ℕ) (hn : 1 ≤ n) (c : Fin n → Bool)
    (hbal : 2 * (univ.filter (fun k => c k = true)).card ≤ n) (b : Fin 3 → ℝ)
    (hb : IsLassoMinimizer (fun k => pt (c k)) (fun k => pt (c k) ⬝ᵥ βc 1) (1 / 128) b) :
    27 / 10 ≤ xp ⬝ᵥ b := by
  have hbal0 : (2:ℝ) * ((univ.filter (fun k => c k = true)).card : ℝ) ≤ n := by exact_mod_cast hbal
  have H := lasso_H n c 1 (1 / 128) (-2) (-8) b lasso_βc1_xp lasso_βc1_xm hb
  set np := ((univ.filter (fun k => c k = true)).card : ℝ)
  set nm := ((univ.filter (fun k => ¬ c k = true)).card : ℝ)
  have hsum : np + nm = n := lasso_card_split n c
  have hn' : (0 : ℝ) < np + nm := by rw [hsum]; exact_mod_cast hn
  have hbal' : 2 * np ≤ np + nm := by rw [hsum]; exact hbal0
  have hnp : 0 ≤ np := by positivity
  have hnm : 0 ≤ nm := by positivity
  set a := (np * (-2) - nm * (-8)) / (np + nm) with ha
  have ha' : (np + nm) * a = np * (-2) - nm * (-8) := by
    rw [ha]; field_simp
  have ha3 : 3 ≤ a := by
    rw [ha, le_div_iff₀ hn']; linarith
  have ha8 : a ≤ 8 := by
    rw [ha, div_le_iff₀ hn']; linarith
  have hcore := lasso_core np nm (1 / 128) (-2) (-8) (b 0) (b 1) (b 2) a 64 hnp hnm hn'
    (by norm_num) H ha' (by norm_num) (by norm_num)
  rw [abs_of_pos (by linarith : (0:ℝ) < a)] at hcore
  rw [lasso_xp_dot]
  have hδ : δ0 = 1 / 10 ^ 12 := rfl
  rw [hδ] at hcore ⊢
  norm_num at hcore
  nlinarith [hcore]

end BBDis


-- ===== SelEx =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit
open scoped Matrix

theorem selex_norm_le_l1 {d : ℕ} (b : Fin d → ℝ) : ‖b‖ ≤ l1Norm b := by
  unfold l1Norm
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg (b j)))).2 ?_
  intro j
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg (b j))
    (Finset.mem_univ j)

theorem selex_cont {d n : ℕ} (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) (lam : ℝ) :
    Continuous (fun b => lassoObjective Z W lam b) := by
  unfold lassoObjective l1Norm
  unfold dotProduct
  fun_prop

theorem selex_pos {d n : ℕ} (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) (lam : ℝ)
    (hlam : 0 < lam) : ∃ b, IsLassoMinimizer Z W lam b := by
  have hcont := selex_cont Z W lam
  have hge : ∀ b, lam * ‖b‖ ≤ lassoObjective Z W lam b := by
    intro b
    unfold lassoObjective
    have h1 : 0 ≤ (∑ t, (W t - Z t ⬝ᵥ b) ^ 2) / (Fintype.card (Fin n) : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left (selex_norm_le_l1 b) hlam.le
    linarith
  have htend : Filter.Tendsto (fun b => lassoObjective Z W lam b)
      (Filter.cocompact (Fin d → ℝ)) Filter.atTop :=
    Filter.tendsto_atTop_mono hge (Filter.Tendsto.const_mul_atTop hlam tendsto_norm_cocompact_atTop)
  obtain ⟨b, hb⟩ := hcont.exists_forall_le htend
  exact ⟨b, hb⟩

theorem selex_zero {d n : ℕ} (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) :
    ∃ b, IsLassoMinimizer Z W 0 b := by
  set A : Matrix (Fin n) (Fin d) ℝ := Matrix.of Z with hA
  have hle : LinearMap.range (Aᵀ * A).mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin := by
    rintro x ⟨v, rfl⟩
    refine ⟨A *ᵥ v, ?_⟩
    simp
  have heq : LinearMap.range (Aᵀ * A).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h1 : (Aᵀ * A).rank = Aᵀ.rank := by
      rw [Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
    simpa [Matrix.rank] using h1
  have hmem : Aᵀ *ᵥ W ∈ LinearMap.range (Aᵀ * A).mulVecLin := by
    rw [heq]; exact ⟨W, rfl⟩
  obtain ⟨b0, hb0⟩ := hmem
  have hb0' : (Aᵀ * A) *ᵥ b0 = Aᵀ *ᵥ W := hb0
  refine ⟨b0, fun b => ?_⟩
  have hrow : ∀ (c : Fin d → ℝ) t, Z t ⬝ᵥ c = (A *ᵥ c) t := fun c t => rfl
  have key : ∀ c : Fin d → ℝ, ∑ t, (W t - Z t ⬝ᵥ c) ^ 2 =
      (W - A *ᵥ c) ⬝ᵥ (W - A *ᵥ c) := by
    intro c
    simp only [hrow]
    simp only [dotProduct, Pi.sub_apply, sq]
  have hr0 : Aᵀ *ᵥ (W - A *ᵥ b0) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hb0', sub_self]
  set r0 := W - A *ᵥ b0 with hr0def
  set u := A *ᵥ (b - b0) with hu
  have hsplit : W - A *ᵥ b = r0 - u := by
    rw [hr0def, hu, Matrix.mulVec_sub]; abel
  have hcross : r0 ⬝ᵥ u = 0 := by
    rw [hu, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hr0, zero_dotProduct]
  have hcross' : u ⬝ᵥ r0 = 0 := by rw [dotProduct_comm]; exact hcross
  have hexp : (r0 - u) ⬝ᵥ (r0 - u) = r0 ⬝ᵥ r0 + u ⬝ᵥ u := by
    simp only [sub_dotProduct, dotProduct_sub, hcross, hcross']
    ring
  have hu0 : 0 ≤ u ⬝ᵥ u := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  unfold lassoObjective
  rw [key b0, key b, hsplit, hexp]
  simp only [zero_mul, add_zero]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem lasso_exists {d n : ℕ} (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) : ∃ b, IsLassoMinimizer Z W lam b := by
  rcases hlam.lt_or_eq with h | h
  · exact selex_pos Z W lam h
  · subst h; exact selex_zero Z W

end BBDis


-- ===== SelMeas =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit
open Filter Topology

section SelMeasGen

variable {d : ℕ}

/-- squared Euclidean norm -/
noncomputable def selmN (b : Fin d → ℝ) : ℝ := ∑ j, b j ^ 2

lemma selmN_nonneg (b : Fin d → ℝ) : 0 ≤ selmN b :=
  Finset.sum_nonneg (fun j _ => sq_nonneg _)

lemma selmN_zero : selmN (0 : Fin d → ℝ) = 0 := by simp [selmN]

lemma selmN_continuous : Continuous (selmN (d := d)) := by
  unfold selmN; fun_prop

lemma selm_norm_le_sqrt (b : Fin d → ℝ) : ‖b‖ ≤ Real.sqrt (selmN b) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun j => ?_)
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)

lemma selm_mid (b c : Fin d → ℝ) :
    selmN (fun j => (b j + c j) / 2) = (selmN b + selmN c) / 2 - selmN (fun j => b j - c j) / 4 := by
  have h : ∀ j, ((b j + c j) / 2) ^ 2 = (b j ^ 2 + c j ^ 2) / 2 - (b j - c j) ^ 2 / 4 := by
    intro j; ring
  simp only [selmN, h, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]

lemma selm_eq_of_selmN_sub (b c : Fin d → ℝ) (h : selmN (fun j => b j - c j) ≤ 0) : b = c := by
  have h0 : selmN (fun j => b j - c j) = 0 := le_antisymm h (selmN_nonneg _)
  unfold selmN at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at h0
  funext j
  have := h0 j (Finset.mem_univ j)
  have : b j - c j = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

lemma selm_isCompact_le (R : ℝ) : IsCompact {b : Fin d → ℝ | selmN b ≤ R} := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_le selmN_continuous continuous_const)
  refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := Real.sqrt R)).subset ?_
  intro b hb
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (selm_norm_le_sqrt b).trans (Real.sqrt_le_sqrt hb)

/-- a bounded sequence whose every subsequential limit (along any `ψ → ∞`) is `c` tends to `c`. -/
lemma selm_tendsto_of_bdd {x : ℕ → (Fin d → ℝ)} {R : ℝ} (hR : ∀ j, ‖x j‖ ≤ R) {c : Fin d → ℝ}
    (h : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ y, Tendsto (x ∘ ψ) atTop (𝓝 y) → y = c) :
    Tendsto x atTop (𝓝 c) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨y, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded (x := fun i => x (ns i))
    (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := R))
    (fun i => by rw [Metric.mem_closedBall, dist_zero_right]; exact hR (ns i))
  refine ⟨ψ, ?_⟩
  have hyc := h (ns ∘ ψ) (hns.comp hψ.tendsto_atTop) y hlim
  subst hyc
  exact hlim

variable {α : Type*} [TopologicalSpace α]

/-- penalized objective -/
noncomputable def selmFp (F : α → (Fin d → ℝ) → ℝ) (ε : ℝ) (a : α) (b : Fin d → ℝ) : ℝ :=
  F a b + ε * selmN b

lemma selm_exists (F : α → (Fin d → ℝ) → ℝ) (hcont : ∀ a, Continuous (F a))
    (hF0 : ∀ a b, 0 ≤ F a b) (a : α) (ε : ℝ) (hε : 0 < ε) :
    ∃ b, ∀ c, selmFp F ε a b ≤ selmFp F ε a c := by
  set K := {b : Fin d → ℝ | selmN b ≤ F a 0 / ε}
  have hK : IsCompact K := selm_isCompact_le _
  have h0K : (0 : Fin d → ℝ) ∈ K := by
    show selmN 0 ≤ F a 0 / ε
    rw [selmN_zero]; exact div_nonneg (hF0 a 0) hε.le
  have hc : Continuous (selmFp F ε a) := by
    unfold selmFp; exact (hcont a).add (continuous_const.mul selmN_continuous)
  obtain ⟨b, hbK, hb⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hc.continuousOn
  refine ⟨b, fun c => ?_⟩
  by_cases hcK : c ∈ K
  · exact hb hcK
  · have h1 : F a 0 / ε < selmN c := lt_of_not_ge hcK
    have h2 : F a 0 < ε * selmN c := by
      rw [div_lt_iff₀ hε] at h1; linarith
    have h3 : selmFp F ε a b ≤ selmFp F ε a 0 := hb h0K
    have h4 : selmFp F ε a 0 = F a 0 := by simp [selmFp, selmN_zero]
    have h5 : ε * selmN c ≤ selmFp F ε a c := by
      unfold selmFp; linarith [hF0 a c]
    linarith

lemma selm_unique (F : α → (Fin d → ℝ) → ℝ)
    (hconv : ∀ a b c, F a (fun j => (b j + c j) / 2) ≤ (F a b + F a c) / 2)
    (a : α) (ε : ℝ) (hε : 0 < ε) (b c : Fin d → ℝ)
    (hb : ∀ e, selmFp F ε a b ≤ selmFp F ε a e) (hc : ∀ e, selmFp F ε a c ≤ selmFp F ε a e) :
    b = c := by
  apply selm_eq_of_selmN_sub
  have h1 := hb (fun j => (b j + c j) / 2)
  have h2 := hc b
  have h3 := hb c
  have hm := selm_mid b c
  have hcv := hconv a b c
  unfold selmFp at h1 h2 h3
  rw [hm] at h1
  have : ε * selmN (fun j => b j - c j) ≤ 0 := by nlinarith
  by_contra hneg
  push Not at hneg
  have := mul_pos hε hneg
  linarith

/-- the penalized minimizer with weight `1/(k+1)` -/
noncomputable def selmG (F : α → (Fin d → ℝ) → ℝ) (k : ℕ) (a : α) : Fin d → ℝ :=
  Classical.epsilon (fun b => ∀ c, selmFp F (1 / ((k : ℝ) + 1)) a b ≤ selmFp F (1 / ((k : ℝ) + 1)) a c)

lemma selmG_spec (F : α → (Fin d → ℝ) → ℝ) (hcont : ∀ a, Continuous (F a))
    (hF0 : ∀ a b, 0 ≤ F a b) (k : ℕ) (a : α) :
    ∀ c, selmFp F (1 / ((k : ℝ) + 1)) a (selmG F k a) ≤ selmFp F (1 / ((k : ℝ) + 1)) a c := by
  have h := selm_exists F hcont hF0 a (1 / ((k : ℝ) + 1)) (by positivity)
  exact Classical.epsilon_spec h

lemma selmG_continuous [SequentialSpace α] (F : α → (Fin d → ℝ) → ℝ)
    (hFc : Continuous (fun p : α × (Fin d → ℝ) => F p.1 p.2))
    (hF0 : ∀ a b, 0 ≤ F a b)
    (hconv : ∀ a b c, F a (fun j => (b j + c j) / 2) ≤ (F a b + F a c) / 2) (k : ℕ) :
    Continuous (selmG F k) := by
  have hcont : ∀ a, Continuous (F a) := fun a =>
    hFc.comp (continuous_const.prodMk continuous_id)
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hFpc : Continuous (fun p : α × (Fin d → ℝ) => selmFp F ε p.1 p.2) := by
    unfold selmFp; exact hFc.add (continuous_const.mul (selmN_continuous.comp continuous_snd))
  rw [continuous_iff_seqContinuous]
  intro u a hu
  -- bound
  have hF0t : Tendsto (fun j => F (u j) 0) atTop (𝓝 (F a 0)) :=
    (hFc.tendsto (a, 0)).comp (hu.prodMk_nhds tendsto_const_nhds)
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hF0t).bddAbove
  have hRj : ∀ j, F (u j) 0 ≤ R := fun j => hR ⟨j, rfl⟩
  have hbd : ∀ j, ‖selmG F k (u j)‖ ≤ Real.sqrt (R / ε) := by
    intro j
    refine (selm_norm_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
    have hs := selmG_spec F hcont hF0 k (u j) 0
    rw [← hεdef] at hs
    unfold selmFp at hs
    rw [selmN_zero, mul_zero, add_zero] at hs
    rw [le_div_iff₀ hε]
    have := hF0 (u j) (selmG F k (u j))
    nlinarith [hRj j]
  apply selm_tendsto_of_bdd hbd
  intro ψ hψ y hy
  apply selm_unique F hconv a ε hε y (selmG F k a) _ (by
    have := selmG_spec F hcont hF0 k a; rwa [← hεdef] at this)
  intro c
  have hlim1 : Tendsto (fun i => selmFp F ε (u (ψ i)) (selmG F k (u (ψ i)))) atTop
      (𝓝 (selmFp F ε a y)) :=
    (hFpc.tendsto (a, y)).comp ((hu.comp hψ).prodMk_nhds hy)
  have hlim2 : Tendsto (fun i => selmFp F ε (u (ψ i)) c) atTop (𝓝 (selmFp F ε a c)) :=
    (hFpc.tendsto (a, c)).comp ((hu.comp hψ).prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' hlim1 hlim2 (fun i => ?_)
  have := selmG_spec F hcont hF0 k (u (ψ i)) c
  rwa [← hεdef] at this

lemma selmG_tendsto (F : α → (Fin d → ℝ) → ℝ) (hcont : ∀ a, Continuous (F a))
    (hF0 : ∀ a b, 0 ≤ F a b)
    (hconv : ∀ a b c, F a (fun j => (b j + c j) / 2) ≤ (F a b + F a c) / 2) (a : α)
    (hex : ∃ b, ∀ c, F a b ≤ F a c) :
    ∃ bs, (∀ c, F a bs ≤ F a c) ∧ Tendsto (fun k => selmG F k a) atTop (𝓝 bs) := by
  obtain ⟨b0, hb0⟩ := hex
  set S := {b : Fin d → ℝ | ∀ c, F a b ≤ F a c}
  have hSc : IsClosed S := by
    have : S = ⋂ c, {b | F a b ≤ F a c} := by ext b; simp [S]
    rw [this]
    exact isClosed_iInter (fun c => isClosed_le (hcont a) continuous_const)
  set K := S ∩ {b | selmN b ≤ selmN b0}
  have hK : IsCompact K := (selm_isCompact_le _).inter_left hSc
  obtain ⟨bs, ⟨hbsS, -⟩, hbs⟩ := hK.exists_isMinOn ⟨b0, hb0, show selmN b0 ≤ selmN b0 from le_refl _⟩
    selmN_continuous.continuousOn
  have hmin : ∀ c ∈ S, selmN bs ≤ selmN c := by
    intro c hc
    by_cases h : selmN c ≤ selmN b0
    · exact hbs ⟨hc, h⟩
    · have := hbs (show b0 ∈ K from ⟨hb0, show selmN b0 ≤ selmN b0 from le_refl _⟩)
      change selmN bs ≤ selmN b0 at this
      linarith [lt_of_not_ge h]
  have huniq : ∀ c ∈ S, selmN c ≤ selmN bs → c = bs := by
    intro c hc hcn
    apply selm_eq_of_selmN_sub
    have hmS : (fun j => (c j + bs j) / 2) ∈ S := by
      intro e
      have h1 := hconv a c bs
      have h2 := hc bs
      have h3 := hbsS c
      have h4 := hc e
      linarith
    have := hmin _ hmS
    rw [selm_mid] at this
    linarith
  refine ⟨bs, hbsS, ?_⟩
  -- properties of the penalized minimizers
  have hkey : ∀ k : ℕ, selmN (selmG F k a) ≤ selmN bs ∧
      F a (selmG F k a) ≤ F a bs + selmN bs * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hs := selmG_spec F hcont hF0 k a bs
    unfold selmFp at hs
    have h1 := hbsS (selmG F k a)
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hn := selmN_nonneg (selmG F k a)
    constructor
    · have : 1 / ((k : ℝ) + 1) * selmN (selmG F k a) ≤ 1 / ((k : ℝ) + 1) * selmN bs := by
        linarith
      exact le_of_mul_le_mul_left this hε
    · nlinarith
  apply selm_tendsto_of_bdd (R := Real.sqrt (selmN bs))
    (fun k => (selm_norm_le_sqrt _).trans (Real.sqrt_le_sqrt (hkey k).1))
  intro ψ hψ y hy
  apply huniq
  · intro c
    have hlimL : Tendsto (fun i => F a (selmG F (ψ i) a)) atTop (𝓝 (F a y)) :=
      ((hcont a).tendsto y).comp hy
    have hz : Tendsto (fun i => F a bs + selmN bs * (1 / ((ψ i : ℝ) + 1))) atTop
        (𝓝 (F a bs + selmN bs * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ))
    rw [mul_zero, add_zero] at hz
    have : F a y ≤ F a bs := le_of_tendsto_of_tendsto' hlimL hz (fun i => (hkey (ψ i)).2)
    exact this.trans (hbsS c)
  · have hlimN : Tendsto (fun i => selmN (selmG F (ψ i) a)) atTop (𝓝 (selmN y)) :=
      (selmN_continuous.tendsto y).comp hy
    exact le_of_tendsto' hlimN (fun i => (hkey (ψ i)).1)

end SelMeasGen

section SelMeasLasso

variable {d : ℕ}

lemma selm_lasso_cont {n : ℕ} (lam : ℝ) :
    Continuous (fun p : ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) × (Fin d → ℝ) =>
      lassoObjective p.1.1 p.1.2 lam p.2) := by
  unfold lassoObjective l1Norm dotProduct
  fun_prop

lemma selm_lasso_nonneg {n : ℕ} (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (b : Fin d → ℝ) : 0 ≤ lassoObjective Z W lam b := by
  unfold lassoObjective l1Norm
  have h1 : 0 ≤ ∑ t, (W t - Z t ⬝ᵥ b) ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ j, |b j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have := mul_nonneg hlam h2
  have := div_nonneg h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n)))
  linarith

lemma selm_lasso_conv {n : ℕ} (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (b c : Fin d → ℝ) :
    lassoObjective Z W lam (fun j => (b j + c j) / 2) ≤
      (lassoObjective Z W lam b + lassoObjective Z W lam c) / 2 := by
  unfold lassoObjective l1Norm
  have h1 : ∀ t, (W t - Z t ⬝ᵥ fun j => (b j + c j) / 2) ^ 2 ≤
      ((W t - Z t ⬝ᵥ b) ^ 2 + (W t - Z t ⬝ᵥ c) ^ 2) / 2 := by
    intro t
    have : (Z t ⬝ᵥ fun j => (b j + c j) / 2) = (Z t ⬝ᵥ b + Z t ⬝ᵥ c) / 2 := by
      simp only [dotProduct, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [this]
    nlinarith [sq_nonneg (Z t ⬝ᵥ b - Z t ⬝ᵥ c)]
  have h2 : ∀ j, |(b j + c j) / 2| ≤ (|b j| + |c j|) / 2 := by
    intro j
    rw [abs_div, abs_two]
    have := abs_add_le (b j) (c j)
    linarith
  have s1 := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => h1 t)
  have s2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h2 j)
  rw [← Finset.sum_div, Finset.sum_add_distrib] at s1 s2
  have hn : (0 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := Nat.cast_nonneg _
  have e1 := div_le_div_of_nonneg_right s1 hn
  have e2 := mul_le_mul_of_nonneg_left s2 hlam
  have : (∑ t, (W t - Z t ⬝ᵥ b) ^ 2 + ∑ t, (W t - Z t ⬝ᵥ c) ^ 2) / 2 /
      (Fintype.card (Fin n) : ℝ) =
      ((∑ t, (W t - Z t ⬝ᵥ b) ^ 2) / (Fintype.card (Fin n) : ℝ) +
        (∑ t, (W t - Z t ⬝ᵥ c) ^ 2) / (Fintype.card (Fin n) : ℝ)) / 2 := by ring
  rw [this] at e1
  nlinarith

end SelMeasLasso

/-- the LASSO objective as a function of the data -/
noncomputable def selmF (d n : ℕ) (lam : ℝ) (a : (Fin n → Fin d → ℝ) × (Fin n → ℝ))
    (b : Fin d → ℝ) : ℝ := lassoObjective a.1 a.2 lam b

/-- the selector: limit of the Tikhonov-penalized minimizers -/
noncomputable def selmSel (d : ℕ) : LassoSelector d := fun n Z W lam =>
  if 0 ≤ lam then limUnder atTop (fun k => selmG (selmF d n lam) k (Z, W)) else 0

lemma selmF_cont (d n : ℕ) (lam : ℝ) :
    Continuous (fun p : ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) × (Fin d → ℝ) =>
      selmF d n lam p.1 p.2) := by
  unfold selmF; exact selm_lasso_cont (d := d) (n := n) lam

lemma selmF_cont' (d n : ℕ) (lam : ℝ) (a : (Fin n → Fin d → ℝ) × (Fin n → ℝ)) :
    Continuous (selmF d n lam a) := by
  unfold selmF lassoObjective l1Norm dotProduct; fun_prop

lemma selm_key (d : ℕ)
    (hex : ∀ (n : ℕ) (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) (lam : ℝ), 0 ≤ lam →
      ∃ b, IsLassoMinimizer Z W lam b)
    (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (a : (Fin n → Fin d → ℝ) × (Fin n → ℝ)) :
    ∃ bs, (∀ c, selmF d n lam a bs ≤ selmF d n lam a c) ∧
      Tendsto (fun k => selmG (selmF d n lam) k a) atTop (𝓝 bs) :=
  selmG_tendsto (selmF d n lam) (selmF_cont' d n lam)
    (fun a b => selm_lasso_nonneg a.1 a.2 lam hlam b)
    (fun a b c => selm_lasso_conv a.1 a.2 lam hlam b c) a (hex n a.1 a.2 lam hlam)

lemma selmSel_eq (d n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) :
    selmSel d n Z W lam = limUnder atTop (fun k => selmG (selmF d n lam) k (Z, W)) := by
  unfold selmSel; rw [if_pos hlam]

theorem measurable_selector_of_exists (d : ℕ)
    (hex : ∀ (n : ℕ) (Z : Fin n → Fin d → ℝ) (W : Fin n → ℝ) (lam : ℝ), 0 ≤ lam →
      ∃ b, IsLassoMinimizer Z W lam b) :
    ∃ sel : LassoSelector d, IsLassoSelector sel ∧ ∀ (n : ℕ) (lam : ℝ),
      Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) => sel n p.1 p.2 lam) := by
  refine ⟨selmSel d, ?_, ?_⟩
  · intro n Z W lam hlam
    obtain ⟨bs, hbs, hlim⟩ := selm_key d hex n lam hlam (Z, W)
    rw [selmSel_eq d n lam hlam, hlim.limUnder_eq]
    exact hbs
  · intro n lam
    by_cases hlam : 0 ≤ lam
    · have hmeas : ∀ k, Measurable (selmG (selmF d n lam) k) := fun k =>
        (selmG_continuous (selmF d n lam) (selmF_cont d n lam)
          (fun a b => selm_lasso_nonneg a.1 a.2 lam hlam b)
          (fun a b c => selm_lasso_conv a.1 a.2 lam hlam b c) k).measurable
      apply measurable_of_tendsto_metrizable' atTop hmeas
      rw [tendsto_pi_nhds]
      intro a
      obtain ⟨bs, hbs, hlim⟩ := selm_key d hex n lam hlam a
      rw [selmSel_eq d n lam hlam, hlim.limUnder_eq]
      exact hlim
    · have : (fun p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) => selmSel d n p.1 p.2 lam) =
          fun _ => 0 := by
        funext p; unfold selmSel; rw [if_neg hlam]
      rw [this]; exact measurable_const

end BBDis


-- ===== Dyn =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit

/-- block uniqueness -/
theorem dyn_block_unique (M n n' j j' : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) (hj' : 1 ≤ j')
    (hjM' : j' ≤ M) (he : (2 ^ n - 1) * M + j = (2 ^ n' - 1) * M + j') : n = n' ∧ j = j' := by
  have key : ∀ a b : ℕ, a < b → ∀ u v : ℕ, 1 ≤ u → u ≤ M → 1 ≤ v → v ≤ M →
      (2 ^ a - 1) * M + u ≠ (2 ^ b - 1) * M + v := by
    intro a b hab u v hu huM hv hvM heq
    have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h3 : (2 ^ a - 1) + 1 ≤ 2 ^ b - 1 := by rw [pow_succ] at h1; omega
    have h4 : ((2 ^ a - 1) + 1) * M ≤ (2 ^ b - 1) * M := Nat.mul_le_mul_right _ h3
    rw [add_mul, one_mul] at h4
    omega
  rcases lt_trichotomy n n' with h | h | h
  · exact absurd he (key n n' h j j' hj hjM hj' hjM')
  · subst h; exact ⟨rfl, by omega⟩
  · exact absurd he.symm (key n' n h j' j hj' hjM' hj hjM)

theorem dyn_forced_unique (K q t : ℕ) (i i' : Fin K) (hi : t ∈ forcedSet K q i)
    (hi' : t ∈ forcedSet K q i') : i = i' := by
  obtain ⟨n, j, hj1, hj2, rfl⟩ := hi
  obtain ⟨n', j', hj1', hj2', he⟩ := hi'
  have hK : i.val + 1 ≤ K := i.isLt
  have hK' : i'.val + 1 ≤ K := i'.isLt
  have hjM : j ≤ K * q := by
    calc j ≤ q * (i.val + 1) := hj2
      _ ≤ q * K := Nat.mul_le_mul_left _ hK
      _ = K * q := by ring
  have hjM' : j' ≤ K * q := by
    calc j' ≤ q * (i'.val + 1) := hj2'
      _ ≤ q * K := Nat.mul_le_mul_left _ hK'
      _ = K * q := by ring
  have he' : (2 ^ n - 1) * (K * q) + j = (2 ^ n' - 1) * (K * q) + j' := by
    rw [← mul_assoc, ← mul_assoc]; exact he
  obtain ⟨-, rfl⟩ := dyn_block_unique (K * q) n n' j j' (by omega) hjM (by omega) hjM' he'
  apply Fin.ext
  rcases lt_trichotomy i.val i'.val with h | h | h
  · have : q * (i.val + 1) ≤ q * i'.val := Nat.mul_le_mul_left _ h
    omega
  · exact h
  · have : q * (i'.val + 1) ≤ q * i.val := Nat.mul_le_mul_left _ h
    omega

theorem dyn_not_forced (q m t : ℕ) (ht1 : 2 ^ m * (2 * q) < t)
    (ht2 : t ≤ (2 ^ (m + 1) - 1) * (2 * q)) (i : Fin 2) : t ∉ forcedSet 2 q i := by
  rintro ⟨n, j, hj1, hj2, rfl⟩
  have hK : i.val + 1 ≤ 2 := i.isLt
  have hjM : j ≤ 2 * q := by
    calc j ≤ q * (i.val + 1) := hj2
      _ ≤ q * 2 := Nat.mul_le_mul_left _ hK
      _ = 2 * q := by ring
  have hassoc : (2 ^ n - 1) * 2 * q = (2 ^ n - 1) * (2 * q) := by ring
  rw [hassoc] at ht1 ht2
  rcases le_or_gt n m with h | h
  · have h1 : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h3 : (2 ^ n - 1) * (2 * q) + 2 * q ≤ 2 ^ m * (2 * q) := by
      have : (2 ^ n - 1 + 1) * (2 * q) ≤ 2 ^ m * (2 * q) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this; exact this
    omega
  · have h1 : 2 ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
    have h3 : (2 ^ (m + 1) - 1) * (2 * q) ≤ (2 ^ n - 1) * (2 * q) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

section hist
variable {d K : ℕ} [NeZero K] (sel : LassoSelector d) (tb : ArgmaxRule K)
    (q : ℕ) (h lam1 lam20 : ℝ) (x : ℕ → Fin d → ℝ) (r : ℕ → Fin K → ℝ)

theorem dyn_hist_stable (t : ℕ) : ∀ s ≤ t,
    armHistory sel tb q h lam1 lam20 x r t s = armHistory sel tb q h lam1 lam20 x r s s := by
  induction t with
  | zero => intro s hs; rw [Nat.le_zero.mp hs]
  | succ t ih =>
    intro s hs
    rcases Nat.lt_or_eq_of_le hs with hs | hs
    · have hne : s ≠ t + 1 := by omega
      rw [armHistory, Function.update_of_ne hne]
      exact ih s (by omega)
    · rw [hs]

theorem dyn_hist_succ (t : ℕ) :
    armHistory sel tb q h lam1 lam20 x r (t + 1) (t + 1) =
      banditStep sel tb q h lam1 lam20 (t + 1) x
        (fun s => r s (armHistory sel tb q h lam1 lam20 x r t s))
        (armHistory sel tb q h lam1 lam20 x r t) := by
  rw [armHistory, Function.update_self]

theorem dyn_hist_forced (s : ℕ) (hs : 1 ≤ s) (i : Fin K) (hi : s ∈ forcedSet K q i) :
    armHistory sel tb q h lam1 lam20 x r s s = i := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [dyn_hist_succ]
  have hf : ∃ i : Fin K, s' + 1 ∈ forcedSet K q i := ⟨i, hi⟩
  unfold banditStep
  rw [dif_pos hf]
  exact dyn_forced_unique K q _ _ _ (Classical.choose_spec hf) hi

theorem dyn_hist_forced_le (t s : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) (i : Fin K)
    (hi : s ∈ forcedSet K q i) :
    armHistory sel tb q h lam1 lam20 x r t s = i := by
  rw [dyn_hist_stable sel tb q h lam1 lam20 x r t s hst]
  exact dyn_hist_forced sel tb q h lam1 lam20 x r s hs i hi

end hist

theorem dyn_lassoEst_congr {d : ℕ} (sel : LassoSelector d) (S : Finset ℕ) (x x' : ℕ → Fin d → ℝ)
    (y y' : ℕ → ℝ) (lam : ℝ) (hx : ∀ s ∈ S, x s = x' s) (hy : ∀ s ∈ S, y s = y' s) :
    lassoEst sel S x y lam = lassoEst sel S x' y' lam := by
  unfold lassoEst
  split_ifs with hS
  · rfl
  · congr 1
    · funext k; exact hx _ (Finset.orderEmbOfFin_mem S rfl k)
    · funext k; exact hy _ (Finset.orderEmbOfFin_mem S rfl k)

theorem dyn_banditStep_congr {d K : ℕ} [NeZero K] (sel : LassoSelector d) (tb : ArgmaxRule K)
    (q : ℕ) (h lam1 lam20 : ℝ) (t : ℕ) (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ)
    (past : ℕ → Fin K) (hx : ∀ s ≤ t, x s = x' s) (hy : ∀ s < t, y s = y' s) :
    banditStep sel tb q h lam1 lam20 t x y past = banditStep sel tb q h lam1 lam20 t x' y' past := by
  have hfs : ∀ i : Fin K, lassoEst sel (forcedUpTo K q i (t - 1)) x y lam1 =
      lassoEst sel (forcedUpTo K q i (t - 1)) x' y' lam1 := by
    intro i
    apply dyn_lassoEst_congr
    · intro s hs
      unfold forcedUpTo at hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      exact hx s (by omega)
    · intro s hs
      unfold forcedUpTo at hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      exact hy s (by omega)
  have has : ∀ i : Fin K,
      lassoEst sel ((Finset.Icc 1 (t - 1)).filter (fun s => past s = i)) x y
        (lam2 lam20 d (t - 1)) =
      lassoEst sel ((Finset.Icc 1 (t - 1)).filter (fun s => past s = i)) x' y'
        (lam2 lam20 d (t - 1)) := by
    intro i
    apply dyn_lassoEst_congr
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      exact hx s (by omega)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      exact hy s (by omega)
  have hxt : x t = x' t := hx t le_rfl
  unfold banditStep
  split_ifs with hf
  · rfl
  · simp only []
    simp only [hfs, has, hxt]

theorem dyn_hist_congr {d K : ℕ} [NeZero K] (sel : LassoSelector d) (tb : ArgmaxRule K)
    (q : ℕ) (h lam1 lam20 : ℝ) (x x' : ℕ → Fin d → ℝ) (r r' : ℕ → Fin K → ℝ) (t : ℕ)
    (hx : ∀ s ≤ t, x s = x' s) (hr : ∀ s ≤ t, r s = r' s) :
    armHistory sel tb q h lam1 lam20 x r t = armHistory sel tb q h lam1 lam20 x' r' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs => hx s (by omega)) (fun s hs => hr s (by omega))
    rw [armHistory, armHistory, ih']
    congr 1
    apply dyn_banditStep_congr
    · exact hx
    · intro s hs
      exact congrFun (hr s (by omega)) _

theorem arm_prefix (sel : LassoSelector 3) (tb : ArgmaxRule 2) (q : ℕ) (h lam1 lam20 : ℝ)
    (t : ℕ) (ω ω' : Ωc) (hω : ∀ s ≤ t, ω s = ω' s) :
    lassoBanditArm sel tb q h lam1 lam20 Xc εc βc ω t =
      lassoBanditArm sel tb q h lam1 lam20 Xc εc βc ω' t := by
  unfold lassoBanditArm
  rw [dyn_hist_congr sel tb q h lam1 lam20 (fun s => Xc s ω) (fun s => Xc s ω')
    (fun s i => Xc s ω ⬝ᵥ βc i + εc i s ω) (fun s i => Xc s ω' ⬝ᵥ βc i + εc i s ω') t]
  · intro s hs; simp only [Xc, hω s hs]
  · intro s hs; funext i; simp only [Xc, εc, hω s hs]


theorem dyn_khat (tb : ArgmaxRule 2) (htb : IsArgmaxRule tb) (s v : Fin 2 → ℝ)
    (h0 : v 0 ≤ 11 / 10) (h1 : 27 / 10 ≤ v 1) :
    tb s (univ.filter (fun i => (⨆ j, v j) - 1 / 2 ≤ v i)) = 1 := by
  have hbdd : BddAbove (Set.range v) := Finite.bddAbove_range v
  have hsup1 : v 1 ≤ ⨆ j, v j := le_ciSup hbdd 1
  have hsupl : (⨆ j, v j) ≤ v 1 + 1 / 2 := by
    apply ciSup_le
    intro j
    fin_cases j
    · simp; linarith
    · simp
  have hmem1 : (1 : Fin 2) ∈ univ.filter (fun i => (⨆ j, v j) - 1 / 2 ≤ v i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith
  have hnot0 : (0 : Fin 2) ∉ univ.filter (fun i => (⨆ j, v j) - 1 / 2 ≤ v i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; linarith
  have hm := (htb s _ ⟨1, hmem1⟩).1
  set r := tb s (univ.filter (fun i => (⨆ j, v j) - 1 / 2 ≤ v i))
  have : r ≠ 0 := fun h => hnot0 (h ▸ hm)
  revert this
  generalize r = r'
  fin_cases r' <;> simp

theorem dyn_count (S : Finset ℕ) (ω : Ωc) :
    (univ.filter (fun k : Fin S.card => ω (S.orderEmbOfFin rfl k) = true)).card =
      (S.filter (fun s => ω s = true)).card := by
  apply Finset.card_bij (fun k _ => S.orderEmbOfFin rfl k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨Finset.orderEmbOfFin_mem S rfl k, hk⟩
  · intro a _ b _ hab
    exact (S.orderEmbOfFin rfl).injective hab
  · intro s hs
    simp only [Finset.mem_filter] at hs
    obtain ⟨hsS, hst⟩ := hs
    refine ⟨(S.orderIsoOfFin rfl).symm ⟨s, hsS⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      exact hst
    · rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem dyn_est_min (sel : LassoSelector 3) (hsel : IsLassoSelector sel) (ω : Ωc) (j : Fin 2)
    (S : Finset ℕ) (hS : S.Nonempty) (y : ℕ → ℝ) (hy : ∀ s ∈ S, y s = pt (ω s) ⬝ᵥ βc j) :
    IsLassoMinimizer (fun k : Fin S.card => pt (ω (S.orderEmbOfFin rfl k)))
      (fun k => pt (ω (S.orderEmbOfFin rfl k)) ⬝ᵥ βc j) (1 / 128)
      (lassoEst sel S (fun s => Xc s ω) y (1 / 128)) := by
  unfold lassoEst
  rw [if_neg hS.ne_empty]
  have hm := hsel S.card (fun k => Xc (S.orderEmbOfFin rfl k) ω)
    (fun k => y (S.orderEmbOfFin rfl k)) (1 / 128) (by norm_num)
  have hfun : (fun k => y (S.orderEmbOfFin rfl k)) =
      fun k => pt (ω (S.orderEmbOfFin rfl k)) ⬝ᵥ βc j :=
    funext fun k => hy _ (Finset.orderEmbOfFin_mem S rfl k)
  rw [hfun] at hm ⊢
  exact hm

theorem dyn_forced_nonempty (q t' : ℕ) (hq : 1 ≤ q) (ht' : 2 * q ≤ t') (j : Fin 2) :
    (forcedUpTo 2 q j t').Nonempty := by
  refine ⟨q * j.val + 1, ?_⟩
  have hj : j.val + 1 ≤ 2 := j.isLt
  have : q * (j.val + 1) ≤ q * 2 := Nat.mul_le_mul_left _ hj
  unfold forcedUpTo
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by rw [mul_add] at this; omega⟩, 0, q * j.val + 1, le_rfl, ?_, by simp⟩
  rw [mul_add]; omega

theorem dyn_v0 (sel : LassoSelector 3) (hsel : IsLassoSelector sel) (ω : Ωc) (q t' : ℕ)
    (hq : 1 ≤ q) (ht' : 2 * q ≤ t') (hωt : ω (t' + 1) = true) (y : ℕ → ℝ)
    (hy : ∀ s ∈ forcedUpTo 2 q 0 t', y s = pt (ω s) ⬝ᵥ βc 0) :
    Xc (t' + 1) ω ⬝ᵥ lassoEst sel (forcedUpTo 2 q 0 t') (fun s => Xc s ω) y (1 / 128)
      ≤ 11 / 10 := by
  have hS := dyn_forced_nonempty q t' hq ht' 0
  have hm := dyn_est_min sel hsel ω 0 _ hS y hy
  have hx : Xc (t' + 1) ω = xp := by simp [Xc, pt, hωt]
  rw [hx]
  exact lasso_arm0_pred _ (Finset.card_pos.mpr hS) _ _ hm

theorem dyn_v1 (sel : LassoSelector 3) (hsel : IsLassoSelector sel) (ω : Ωc) (q t' : ℕ)
    (hq : 1 ≤ q) (ht' : 2 * q ≤ t') (hωt : ω (t' + 1) = true)
    (hbal : 2 * ((forcedUpTo 2 q 1 t').filter (fun s => ω s = true)).card ≤
      (forcedUpTo 2 q 1 t').card) (y : ℕ → ℝ)
    (hy : ∀ s ∈ forcedUpTo 2 q 1 t', y s = pt (ω s) ⬝ᵥ βc 1) :
    27 / 10 ≤
      Xc (t' + 1) ω ⬝ᵥ lassoEst sel (forcedUpTo 2 q 1 t') (fun s => Xc s ω) y (1 / 128) := by
  have hS := dyn_forced_nonempty q t' hq ht' 1
  have hm := dyn_est_min sel hsel ω 1 _ hS y hy
  have hx : Xc (t' + 1) ω = xp := by simp [Xc, pt, hωt]
  rw [hx]
  refine lasso_arm1_pred _ (Finset.card_pos.mpr hS) _ ?_ _ hm
  rw [dyn_count]; exact hbal

theorem arm_eq_one_of_good (sel : LassoSelector 3) (hsel : IsLassoSelector sel)
    (tb : ArgmaxRule 2) (htb : IsArgmaxRule tb) (q : ℕ) (hq : 1 ≤ q) (lam20 : ℝ) (m t : ℕ)
    (ht1 : 2 ^ m * (2 * q) < t) (ht2 : t ≤ (2 ^ (m + 1) - 1) * (2 * q)) (ω : Ωc)
    (hωt : ω t = true)
    (hbal : 2 * ((forcedUpTo 2 q 1 (t - 1)).filter (fun s => ω s = true)).card ≤
      (forcedUpTo 2 q 1 (t - 1)).card) :
    lassoBanditArm sel tb q 1 (1 / 128) lam20 Xc εc βc ω t = 1 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hbal
  have hf : ¬ ∃ i : Fin 2, t' + 1 ∈ forcedSet 2 q i :=
    fun ⟨i, hi⟩ => dyn_not_forced q m _ ht1 ht2 i hi
  have ht' : 2 * q ≤ t' := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 1 * (2 * q) ≤ 2 ^ m * (2 * q) := Nat.mul_le_mul_right _ this
    omega
  unfold lassoBanditArm
  rw [dyn_hist_succ]
  unfold banditStep
  rw [dif_neg hf]
  simp only [Nat.add_sub_cancel]
  have hyj : ∀ j : Fin 2, ∀ s ∈ forcedUpTo 2 q j t',
      (fun s => Xc s ω ⬝ᵥ βc (armHistory sel tb q 1 (1 / 128) lam20 (fun s => Xc s ω)
          (fun s i => Xc s ω ⬝ᵥ βc i + εc i s ω) t' s) +
        εc (armHistory sel tb q 1 (1 / 128) lam20 (fun s => Xc s ω)
          (fun s i => Xc s ω ⬝ᵥ βc i + εc i s ω) t' s) s ω) s = pt (ω s) ⬝ᵥ βc j := by
    intro j s hs
    have hs' := hs
    unfold forcedUpTo at hs'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs'
    simp only []
    rw [dyn_hist_forced_le sel tb q 1 (1 / 128) lam20 _ _ t' s hs'.1.1 hs'.1.2 j hs'.2]
    simp [εc, Xc]
  exact dyn_khat tb htb _ _ (dyn_v0 sel hsel ω q t' hq ht' hωt _ (hyj 0))
    (dyn_v1 sel hsel ω q t' hq ht' hωt hbal _ (hyj 1))

end BBDis


-- ===== Prob =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit

theorem measurable_of_prefix {β : Type*} [MeasurableSpace β] (t : ℕ) (f : Ωc → β)
    (hf : ∀ ω ω' : Ωc, (∀ s ≤ t, ω s = ω' s) → f ω = f ω') : Measurable f := by
  let proj : Ωc → (Fin (t+1) → Bool) := fun ω s => ω s
  let ext : (Fin (t+1) → Bool) → Ωc := fun v s => if h : s < t+1 then v ⟨s, h⟩ else false
  have hproj : Measurable proj := measurable_pi_lambda _ (fun s => measurable_pi_apply _)
  have heq : f = (fun v => f (ext v)) ∘ proj := by
    funext ω
    apply hf
    intro s hs
    simp only [ext, proj]
    rw [dif_pos (Nat.lt_succ_of_le hs)]
  rw [heq]
  exact (measurable_of_countable _).comp hproj

/-- flip the coordinates in `S` -/
def prob_flip (S : Finset ℕ) (ω : Ωc) : Ωc := fun s => if s ∈ S then !ω s else ω s

theorem prob_coin_map_not : coin.map (fun b : Bool => !b) = coin := by
  have key : ∀ b : Bool, coin {b} = 1 / 2 := by
    intro b
    unfold coin
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  rw [Measure.ext_iff_singleton]
  intro b
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have : (fun b : Bool => !b) ⁻¹' {b} = {!b} := by ext c; cases b <;> cases c <;> simp
  rw [this, key, key]

theorem prob_flip_mp (S : Finset ℕ) : MeasurePreserving (prob_flip S) Pc Pc := by
  have hf : ∀ i : ℕ, Measurable (fun b : Bool => if i ∈ S then !b else b) :=
    fun i => measurable_of_finite _
  refine ⟨?_, ?_⟩
  · exact measurable_pi_lambda _ (fun i => (hf i).comp (measurable_pi_apply i))
  · have h1 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coin) hf
    unfold Pc
    change (Measure.infinitePi fun _ : ℕ => coin).map
      (fun x i => (fun b : Bool => if i ∈ S then !b else b) (x i)) = _
    rw [h1]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp only [hi, if_true]; exact prob_coin_map_not
    · simp only [hi, if_false]; exact Measure.map_id

theorem prob_good (F : Finset ℕ) (t : ℕ) (ht : t ∉ F) :
    (1 / 4 : ℝ≥0∞) ≤
      Pc {ω | ω t = true ∧ 2 * (F.filter (fun s => ω s = true)).card ≤ F.card} := by
  set N := t + F.sup id with hN
  have hsF : ∀ s ∈ F, s ≤ N := fun s hs => by
    have := Finset.le_sup (f := id) hs; simp at this; omega
  have cnt_congr : ∀ ω ω' : Ωc, (∀ s ≤ N, ω s = ω' s) →
      (F.filter (fun s => ω s = true)).card = (F.filter (fun s => ω' s = true)).card := by
    intro ω ω' h
    congr 1
    apply Finset.filter_congr
    intro s hs; rw [h s (hsF s hs)]
  set B : Set Ωc := {ω | 2 * (F.filter (fun s => ω s = true)).card ≤ F.card} with hB
  set A : Set Ωc := {ω | ω t = true} with hA
  have hBm : MeasurableSet B := by
    have : Measurable (fun ω : Ωc => decide (2 * (F.filter (fun s => ω s = true)).card ≤ F.card)) :=
      measurable_of_prefix N _ (fun ω ω' h => by rw [cnt_congr ω ω' h])
    have h2 := this (measurableSet_singleton true)
    convert h2 using 1
    ext ω; simp [B]
  have hAm : MeasurableSet A := by
    show MeasurableSet {ω : Ωc | ω t = true}
    exact measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  -- flipping F
  have hflipF : ∀ ω, (F.filter (fun s => prob_flip F ω s = true)).card
      = F.card - (F.filter (fun s => ω s = true)).card := by
    intro ω
    have e : F.filter (fun s => prob_flip F ω s = true) = F.filter (fun s => ¬ (ω s = true)) := by
      apply Finset.filter_congr
      intro s hs; simp [prob_flip, hs]
    rw [e]
    have := Finset.card_filter_add_card_filter_not (s := F) (fun s => ω s = true)
    omega
  have hB_half : 1 ≤ 2 * Pc B := by
    have h1 : Pc Bᶜ ≤ Pc (prob_flip F ⁻¹' B) := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_compl_iff, B, Set.mem_ofPred_eq, not_le] at hω
      simp only [Set.mem_preimage, B, Set.mem_ofPred_eq]
      rw [hflipF]; omega
    rw [(prob_flip_mp F).measure_preimage hBm.nullMeasurableSet] at h1
    have h2 : Pc B + Pc Bᶜ = 1 := by
      rw [measure_add_measure_compl hBm]; exact measure_univ
    calc (1 : ℝ≥0∞) = Pc B + Pc Bᶜ := h2.symm
      _ ≤ Pc B + Pc B := add_le_add le_rfl h1
      _ = 2 * Pc B := by ring
  -- flipping {t}
  have hpre : prob_flip {t} ⁻¹' (A ∩ B) = B \ A := by
    ext ω
    have hc : (F.filter (fun s => prob_flip {t} ω s = true)) = F.filter (fun s => ω s = true) := by
      apply Finset.filter_congr
      intro s hs
      have : s ≠ t := fun h => ht (h ▸ hs)
      simp [prob_flip, this]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_sdiff, A, B, Set.mem_ofPred_eq, hc]
    simp [prob_flip]
    tauto
  have hAB : Pc (B \ A) = Pc (A ∩ B) := by
    rw [← hpre, (prob_flip_mp {t}).measure_preimage (hAm.inter hBm).nullMeasurableSet]
  have hsplit : Pc B = Pc (A ∩ B) + Pc (B \ A) := by
    rw [Set.inter_comm, measure_inter_add_sdiff B hAm]
  have hgoal : {ω : Ωc | ω t = true ∧ 2 * (F.filter (fun s => ω s = true)).card ≤ F.card}
      = A ∩ B := rfl
  rw [hgoal]
  apply ENNReal.div_le_of_le_mul
  calc (1 : ℝ≥0∞) ≤ 2 * Pc B := hB_half
    _ = 2 * (Pc (A ∩ B) + Pc (A ∩ B)) := by rw [hsplit, hAB]
    _ = Pc (A ∩ B) * 4 := by ring

end BBDis


-- ===== Asym =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit

open Filter Topology in
theorem asym_eventually (A B D c : ℝ) :
    ∀ᶠ x : ℝ in atTop, A * Real.log x ^ 2 + B * Real.log x + D < x / 8 ∧ c ≤ x := by
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have hsum : Tendsto (fun x : ℝ => A * (Real.log x ^ 2 / (1 * x + 0)) +
      B * (Real.log x ^ 1 / (1 * x + 0)) + D * (Real.log x ^ 0 / (1 * x + 0))) atTop (𝓝 0) := by
    have := ((h2.const_mul A).add (h1.const_mul B)).add (h0.const_mul D)
    simpa using this
  have hev := hsum.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop c] with x hx hx0 hxc
  refine ⟨?_, hxc⟩
  simp only [one_mul, add_zero, pow_one, pow_zero] at hx
  have e : A * Real.log x ^ 2 + B * Real.log x + D =
      x * (A * (Real.log x ^ 2 / x) + B * (Real.log x / x) + D * (1 / x)) := by
    field_simp
  rw [e]
  have := mul_lt_mul_of_pos_left hx hx0
  linarith

open Filter Topology in
theorem exists_large_m (q : ℕ) (hq : 1 ≤ q) (A B D : ℝ) (N : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ N ≤ (2 ^ (m + 1) - 1) * (2 * q) ∧
      A * Real.log (((2 ^ (m + 1) - 1) * (2 * q) : ℕ) : ℝ) ^ 2 +
          B * Real.log (((2 ^ (m + 1) - 1) * (2 * q) : ℕ) : ℝ) + D <
        3 / 4 * (((2 ^ m - 1) * (2 * q) : ℕ) : ℝ) := by
  have hT : ∀ m : ℕ, m ≤ (2 ^ (m + 1) - 1) * (2 * q) := by
    intro m
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h3 : 2 ^ (m + 1) - 1 ≤ (2 ^ (m + 1) - 1) * (2 * q) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have htend : Tendsto (fun m : ℕ => (((2 ^ (m + 1) - 1) * (2 * q) : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast hT m
  have hev := htend.eventually (asym_eventually A B D (3 * q))
  obtain ⟨m, hm, hm1, hmN⟩ := (hev.and ((eventually_ge_atTop 1).and (eventually_ge_atTop N))).exists
  refine ⟨m, hm1, le_trans hmN (hT m), ?_⟩
  obtain ⟨hf, hc⟩ := hm
  have hX : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hX1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have eT : (((2 ^ (m + 1) - 1) * (2 * q) : ℕ) : ℝ) = (2 * (2 : ℝ) ^ m - 1) * (2 * q) := by
    rw [Nat.cast_mul, Nat.cast_sub hX1, h2]; push_cast; ring
  have eR : (((2 ^ m - 1) * (2 * q) : ℕ) : ℝ) = ((2 : ℝ) ^ m - 1) * (2 * q) := by
    rw [Nat.cast_mul, Nat.cast_sub hX]; push_cast; ring
  rw [eR]
  rw [eT] at hc
  have : A * Real.log (((2 ^ (m + 1) - 1) * (2 * q) : ℕ) : ℝ) ^ 2 +
      B * Real.log (((2 ^ (m + 1) - 1) * (2 * q) : ℕ) : ℝ) + D <
      (2 * (2 : ℝ) ^ m - 1) * (2 * q) / 8 := by rw [← eT]; exact hf
  nlinarith

end BBDis


-- ===== Main =====

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace BBDis
open BastaniBayati.LassoBandit

theorem tbc_spec : IsArgmaxRule tbc := by
  intro s S hS
  classical
  unfold tbc
  by_cases h0 : (0 : Fin 2) ∈ S
  · by_cases h1 : (1 : Fin 2) ∈ S
    · by_cases hle : s 1 ≤ s 0
      · have hc : (0 : Fin 2) ∈ S ∧ ((1 : Fin 2) ∉ S ∨ s 1 ≤ s 0) := ⟨h0, Or.inr hle⟩
        simp only [hc]
        refine ⟨h0, fun j _ => ?_⟩
        fin_cases j
        · exact le_rfl
        · exact hle
      · have hc : ¬ ((0 : Fin 2) ∈ S ∧ ((1 : Fin 2) ∉ S ∨ s 1 ≤ s 0)) := by
          rintro ⟨_, h | h⟩
          · exact h h1
          · exact hle h
        simp only [hc, if_false]
        refine ⟨h1, fun j _ => ?_⟩
        fin_cases j
        · exact (not_le.1 hle).le
        · exact le_rfl
    · have hc : (0 : Fin 2) ∈ S ∧ ((1 : Fin 2) ∉ S ∨ s 1 ≤ s 0) := ⟨h0, Or.inl h1⟩
      simp only [hc]
      refine ⟨h0, fun j hj => ?_⟩
      fin_cases j
      · exact le_rfl
      · exact absurd hj h1
  · have hc : ¬ ((0 : Fin 2) ∈ S ∧ ((1 : Fin 2) ∉ S ∨ s 1 ≤ s 0)) := fun h => h0 h.1
    simp only [hc, if_false]
    obtain ⟨j0, hj0⟩ := hS
    have h1 : (1 : Fin 2) ∈ S := by
      fin_cases j0
      · exact absurd hj0 h0
      · exact hj0
    refine ⟨h1, fun j hj => ?_⟩
    fin_cases j
    · exact absurd hj h0
    · exact le_rfl

theorem tbc_meas : ∀ S : Finset (Fin 2), Measurable (fun s : Fin 2 → ℝ => tbc s S) := by
  intro S
  classical
  unfold tbc
  by_cases h0 : (0 : Fin 2) ∈ S
  · by_cases h1 : (1 : Fin 2) ∈ S
    · have hm : MeasurableSet {s : Fin 2 → ℝ | s 1 ≤ s 0} :=
        measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
      have : (fun s : Fin 2 → ℝ =>
          if (0 : Fin 2) ∈ S ∧ ((1 : Fin 2) ∉ S ∨ s 1 ≤ s 0) then (0 : Fin 2) else 1) =
          fun s => if s 1 ≤ s 0 then (0 : Fin 2) else 1 := by
        funext s; simp [h0, h1]
      rw [this]
      exact Measurable.ite hm measurable_const measurable_const
    · simp [h0, h1]
  · simp [h0]

/-- the per-round regret -/
noncomputable def gapf (arm : Ωc → ℕ → Fin 2) (t : ℕ) (ω : Ωc) : ℝ :=
  (⨆ j, Xc t ω ⬝ᵥ βc j) - Xc t ω ⬝ᵥ βc (arm ω t)

lemma gapf_nonneg (arm : Ωc → ℕ → Fin 2) (t : ℕ) (ω : Ωc) : 0 ≤ gapf arm t ω :=
  sub_nonneg.2 (le_ciSup (f := fun j => Xc t ω ⬝ᵥ βc j) (Finite.bddAbove_range _) _)

/-- explicit finite bound on the per-round regret -/
noncomputable def gapM : ℝ :=
  ∑ c : Bool, ∑ i : Fin 2, |(⨆ j, pt c ⬝ᵥ βc j) - pt c ⬝ᵥ βc i|

lemma gapf_le (arm : Ωc → ℕ → Fin 2) (t : ℕ) (ω : Ωc) : ‖gapf arm t ω‖ ≤ gapM := by
  unfold gapf gapM Xc
  rw [Real.norm_eq_abs]
  have h1 : |(⨆ j, pt (ω t) ⬝ᵥ βc j) - pt (ω t) ⬝ᵥ βc (arm ω t)| ≤
      ∑ i : Fin 2, |(⨆ j, pt (ω t) ⬝ᵥ βc j) - pt (ω t) ⬝ᵥ βc i| :=
    Finset.single_le_sum (f := fun i => |(⨆ j, pt (ω t) ⬝ᵥ βc j) - pt (ω t) ⬝ᵥ βc i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ (arm ω t))
  have h2 : ∑ i : Fin 2, |(⨆ j, pt (ω t) ⬝ᵥ βc j) - pt (ω t) ⬝ᵥ βc i| ≤
      ∑ c : Bool, ∑ i : Fin 2, |(⨆ j, pt c ⬝ᵥ βc j) - pt c ⬝ᵥ βc i| :=
    Finset.single_le_sum (f := fun c => ∑ i : Fin 2, |(⨆ j, pt c ⬝ᵥ βc j) - pt c ⬝ᵥ βc i|)
      (fun c _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Finset.mem_univ (ω t))
  exact h1.trans h2

lemma gapf_integrable (sel : LassoSelector 3) (tb : ArgmaxRule 2) (q : ℕ) (h lam1 lam20 : ℝ)
    (t : ℕ) :
    Integrable (gapf (lassoBanditArm sel tb q h lam1 lam20 Xc εc βc) t) Pc := by
  have hmeas : Measurable (gapf (lassoBanditArm sel tb q h lam1 lam20 Xc εc βc) t) := by
    apply measurable_of_prefix t
    intro ω ω' hω
    unfold gapf
    rw [arm_prefix sel tb q h lam1 lam20 t ω ω' hω]
    unfold Xc
    rw [hω t le_rfl]
  exact Integrable.of_bound hmeas.aestronglyMeasurable gapM
    (Filter.Eventually.of_forall (gapf_le _ t))

lemma round_lower (sel : LassoSelector 3) (hsel : IsLassoSelector sel)
    (tb : ArgmaxRule 2) (htb : IsArgmaxRule tb) (q : ℕ) (hq : 1 ≤ q) (lam20 : ℝ) (m t : ℕ)
    (ht1 : 2 ^ m * (2 * q) < t) (ht2 : t ≤ (2 ^ (m + 1) - 1) * (2 * q)) :
    3 / 4 ≤ ∫ ω, gapf (lassoBanditArm sel tb q 1 (1 / 128) lam20 Xc εc βc) t ω ∂Pc := by
  classical
  set F := forcedUpTo 2 q 1 (t - 1) with hF
  set G : Set Ωc := {ω | ω t = true ∧ 2 * (F.filter (fun s => ω s = true)).card ≤ F.card}
    with hG
  have htF : t ∉ F := by
    intro h
    simp only [hF, forcedUpTo, Finset.mem_filter, Finset.mem_Icc] at h
    omega
  have hFle : ∀ s ∈ F, s ≤ t := by
    intro s hs
    simp only [hF, forcedUpTo, Finset.mem_filter, Finset.mem_Icc] at hs
    omega
  have hGm : MeasurableSet G := by
    have hf : Measurable (fun ω : Ωc =>
        decide (ω t = true ∧ 2 * (F.filter (fun s => ω s = true)).card ≤ F.card)) := by
      apply measurable_of_prefix t
      intro ω ω' hω
      have hfil : F.filter (fun s => ω s = true) = F.filter (fun s => ω' s = true) :=
        Finset.filter_congr (fun s hs => by rw [hω s (hFle s hs)])
      rw [hfil, hω t le_rfl]
    have : G = (fun ω : Ωc =>
        decide (ω t = true ∧ 2 * (F.filter (fun s => ω s = true)).card ≤ F.card)) ⁻¹'
          {true} := by
      ext ω; simp [hG]
    rw [this]
    exact hf (measurableSet_singleton _)
  have hpt : ∀ ω, G.indicator (fun _ => (3 : ℝ)) ω ≤
      gapf (lassoBanditArm sel tb q 1 (1 / 128) lam20 Xc εc βc) t ω := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      have harm := arm_eq_one_of_good sel hsel tb htb q hq lam20 m t ht1 ht2 ω hω.1 hω.2
      unfold gapf
      rw [harm]
      have hX : Xc t ω = xp := by simp [Xc, pt, hω.1]
      rw [hX]
      have hsup : xp ⬝ᵥ βc 0 ≤ ⨆ j, xp ⬝ᵥ βc j := le_ciSup (f := fun j => xp ⬝ᵥ βc j) (Finite.bddAbove_range _) 0
      have h0 : xp ⬝ᵥ βc 0 = 1 := by
        simp [xp, βc, dotProduct, Fin.sum_univ_three]
      have h1 : xp ⬝ᵥ βc 1 = -2 := by
        simp [xp, βc, dotProduct, Fin.sum_univ_three, δ0]; norm_num
      linarith
    · rw [Set.indicator_of_notMem hω]
      exact gapf_nonneg _ t ω
  have hint := integral_mono (integrable_const (3 : ℝ) |>.indicator hGm)
    (gapf_integrable sel tb q 1 (1 / 128) lam20 t) hpt
  rw [integral_indicator_const _ hGm, smul_eq_mul] at hint
  have hP : (1 / 4 : ℝ) ≤ Pc.real G := by
    have h := prob_good F t htF
    have : ((1 / 4 : ℝ≥0∞)).toReal ≤ (Pc G).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) h
    simpa [measureReal_def] using this
  linarith

lemma regret_lower (sel : LassoSelector 3) (hsel : IsLassoSelector sel)
    (tb : ArgmaxRule 2) (htb : IsArgmaxRule tb) (q : ℕ) (hq : 1 ≤ q) (lam20 : ℝ) (m : ℕ)
    (hm : 1 ≤ m) :
    3 / 4 * (((2 ^ m - 1) * (2 * q) : ℕ) : ℝ) ≤
      cumRegret Pc Xc βc (lassoBanditArm sel tb q 1 (1 / 128) lam20 Xc εc βc)
        ((2 ^ (m + 1) - 1) * (2 * q)) := by
  unfold cumRegret
  set T := (2 ^ (m + 1) - 1) * (2 * q) with hT
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hX1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsub : Finset.Ioc (2 ^ m * (2 * q)) T ⊆ Finset.Icc 1 T := by
    intro t ht
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢
    constructor
    · have : 1 ≤ 2 ^ m * (2 * q) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    · exact ht.2
  have hcard : (Finset.Ioc (2 ^ m * (2 * q)) T).card = (2 ^ m - 1) * (2 * q) := by
    rw [Nat.card_Ioc, hT, hpow, Nat.sub_mul, Nat.sub_mul, one_mul]
    have h2 : 2 * 2 ^ m * (2 * q) = 2 ^ m * (2 * q) + 2 ^ m * (2 * q) := by ring
    have h3 : 2 * q ≤ 2 ^ m * (2 * q) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [h2]
    generalize 2 ^ m * (2 * q) = P at *
    omega
  calc 3 / 4 * (((2 ^ m - 1) * (2 * q) : ℕ) : ℝ)
      = ∑ t ∈ Finset.Ioc (2 ^ m * (2 * q)) T, (3 / 4 : ℝ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    _ ≤ ∑ t ∈ Finset.Ioc (2 ^ m * (2 * q)) T,
          ∫ ω, gapf (lassoBanditArm sel tb q 1 (1 / 128) lam20 Xc εc βc) t ω ∂Pc := by
        apply Finset.sum_le_sum
        intro t ht
        simp only [Finset.mem_Ioc] at ht
        exact round_lower sel hsel tb htb q hq lam20 m t ht.1 ht.2
    _ ≤ ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, gapf (lassoBanditArm sel tb q 1 (1 / 128) lam20 Xc εc βc) t ω ∂Pc := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro t _ _
        exact integral_nonneg (gapf_nonneg _ t)
    _ = _ := rfl

end BBDis

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
open BastaniBayati.LassoBandit BBDis

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d K : ℕ}
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (X : ℕ → Ω → Fin d → ℝ)
    (ε : Fin K → ℕ → Ω → ℝ) (σ : ℝ≥0) (β : Fin K → Fin d → ℝ)
    (xmax b C0 h pstar φ0 : ℝ) (Kopt Ksub : Finset (Fin K)) (s0 : ℕ)
    (hmodel : IsCovariateNoiseModel P 𝒳 PX X ε σ) (hσ : 0 < σ)
    (hA1 : ParameterSet 𝒳 β xmax b) (hA2 : MarginCondition PX β C0)
    (hA3 : ArmOptimality 𝒳 PX β Kopt Ksub h pstar)
    (hA4 : CompatibilityAssumption 𝒳 PX β Kopt h φ0)
    (hs0 : s0 = sparsity β) (hK : 2 ≤ K) (hd : 2 < d)
    (sel : LassoSelector d) (hsel : IsLassoSelector sel)
    (hsel_meas : ∀ (n : ℕ) (lam : ℝ),
      Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) => sel n p.1 p.2 lam))
    [NeZero K] (tb : ArgmaxRule K) (htb : IsArgmaxRule tb)
    (htb_meas : ∀ S : Finset (Fin K), Measurable (fun s : Fin K → ℝ => tb s S))
    (q T : ℕ)
    (hq : 4 * ⌈q0 d xmax h pstar (C1 s0 σ xmax φ0) (C2 s0 xmax φ0)⌉₊ ≤ q)
    (hT : C5 K q ≤ T),
    cumRegret P X β
        (lassoBanditArm sel tb q h (lam1 s0 xmax h pstar φ0)
          (lam20 s0 pstar φ0 (C1 s0 σ xmax φ0)) X ε β) T ≤
      C3 K C0 xmax pstar (C1 s0 σ xmax φ0) * Real.log T ^ 2 +
        (2 * K * b * xmax * (6 * q + 4) + C3 K C0 xmax pstar (C1 s0 σ xmax φ0) * Real.log d) *
          Real.log T +
        (2 * b * xmax * C5 K q + 2 * K * b * xmax + C4 K b xmax pstar (C2 s0 xmax φ0))) := by
  intro H
  obtain ⟨sel, hsel, hsel_meas⟩ :=
    measurable_selector_of_exists 3 (fun n Z W lam hlam => lasso_exists Z W lam hlam)
  set q : ℕ := 4 * ⌈q0 3 1 1 1 (C1 ((2 : ℕ) : ℝ) ((1 : ℝ≥0) : ℝ) 1 1)
    (C2 ((2 : ℕ) : ℝ) 1 1)⌉₊ with hqdef
  have hq1 : 1 ≤ q := by
    have h20 : (20 : ℝ) / 1 ≤ q0 3 1 1 1 (C1 ((2 : ℕ) : ℝ) ((1 : ℝ≥0) : ℝ) 1 1)
        (C2 ((2 : ℕ) : ℝ) 1 1) := by
      unfold q0
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    rw [div_one] at h20
    have hc : 1 ≤ ⌈q0 3 1 1 1 (C1 ((2 : ℕ) : ℝ) ((1 : ℝ≥0) : ℝ) 1 1)
        (C2 ((2 : ℕ) : ℝ) 1 1)⌉₊ := by
      apply Nat.one_le_iff_ne_zero.2
      intro h0
      rw [Nat.ceil_eq_zero] at h0
      linarith
    rw [hqdef]; omega
  obtain ⟨m, hm1, hNT, hineq⟩ := exists_large_m q hq1
    (C3 ((2 : ℕ) : ℝ) 1 1 1 (C1 ((2 : ℕ) : ℝ) ((1 : ℝ≥0) : ℝ) 1 1))
    (2 * ((2 : ℕ) : ℝ) * bc * 1 * (6 * (q : ℝ) + 4) +
      C3 ((2 : ℕ) : ℝ) 1 1 1 (C1 ((2 : ℕ) : ℝ) ((1 : ℝ≥0) : ℝ) 1 1) * Real.log ((3 : ℕ) : ℝ))
    (2 * bc * 1 * ((C5 2 q : ℕ) : ℝ) + 2 * ((2 : ℕ) : ℝ) * bc * 1 +
      C4 ((2 : ℕ) : ℝ) bc 1 1 (C2 ((2 : ℕ) : ℝ) 1 1))
    (C5 2 q)
  have Hm := @H Ωc _ Pc _ 3 2 𝒳c PXc Xc εc 1 βc 1 bc 1 1 1 1 {0} {1} 2 model one_pos A1 A2 A3 A4
    sparsity_βc.symm le_rfl (by norm_num) sel hsel hsel_meas _ tbc tbc_spec tbc_meas q
    ((2 ^ (m + 1) - 1) * (2 * q)) le_rfl hNT
  have hlam1 : lam1 ((2 : ℕ) : ℝ) 1 1 1 1 = 1 / 128 := by norm_num [lam1]
  rw [hlam1] at Hm
  have hlow := regret_lower sel hsel tbc tbc_spec q hq1
    (lam20 ((2 : ℕ) : ℝ) 1 1 (C1 ((2 : ℕ) : ℝ) ((1 : ℝ≥0) : ℝ) 1 1)) m hm1
  linarith

