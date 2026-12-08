-- Prove2me | solution 1 for MinimaxATE.Learnability.claim_4_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T01:50:00.913084+00:00
-- url     : https://prove2.me/submissions/3a1c3ff8-9968-4837-9fc3-51c4f4834329

import Definitions.hex_83.hex_5a.Def_MinimaxATE_Learnability_DRScore
import Mathlib.Probability.Moments.SubGaussian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

theorem subg_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {K : ℝ≥0}
    (hg : HasSubgaussianMGF g K μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |g x|} ≤ 2 * Real.exp (-t^2 / (2 * K)) := by
  have hsub : {x | t ≤ |g x|} ⊆ {x | t ≤ g x} ∪ {x | t ≤ -g x} := by
    intro x hx
    by_cases h : 0 ≤ g x
    · exact Or.inl (by simpa only [mem_setOf_eq, abs_of_nonneg h] using hx)
    · exact Or.inr (by simpa only [mem_setOf_eq, abs_of_neg (lt_of_not_ge h)] using hx)
  calc
    _ ≤ μ.real ({x | t ≤ g x} ∪ {x | t ≤ -g x}) := measureReal_mono hsub
    _ ≤ μ.real {x | t ≤ g x} + μ.real {x | t ≤ -g x} := measureReal_union_le _ _
    _ ≤ _ := by
      have h := add_le_add (hg.measure_ge_le ht) (hg.neg.measure_ge_le ht)
      simpa only [Pi.neg_apply, two_mul] using h

end MinimaxATE.Learnability

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

noncomputable def maskedLossGap (p p0 : ℝ) (w : Bool × Bool) : ℝ :=
  if w.2 then 2 * (((if w.1 then (1:ℝ) else 0) - p)^2 -
    ((if w.1 then (1:ℝ) else 0) - p0)^2) else 0

instance : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance
instance (p : ℝ) : IsProbabilityMeasure (bernoulliMeasure p) := by
  unfold bernoulliMeasure
  infer_instance

theorem maskedLossGap_integral (p p0 : ℝ) (h0 : p0 ∈ Icc (0:ℝ) 1) :
    (∫ w, maskedLossGap p p0 w ∂(bernoulliMeasure p0).prod fairCoin) = (p-p0)^2 := by
  have H (t : Bool) : (∫ b, maskedLossGap p p0 (t,b) ∂fairCoin) =
      ((if t then (1:ℝ) else 0) - p)^2 - ((if t then (1:ℝ) else 0) - p0)^2 := by
    rw [integral_fintype (Integrable.of_finite), Fintype.univ_bool]
    simp [maskedLossGap, fairCoin, measureReal_def, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _), PMF.uniformOfFintype_apply, smul_eq_mul]
  rw [integral_prod _ (Integrable.of_finite)]
  simp_rw [H]
  unfold bernoulliMeasure
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp only [Set.projIcc_of_mem zero_le_one h0, smul_eq_mul, if_true, Bool.false_eq_true, if_false]
  ring

theorem maskedLossGap_range (p p0 : ℝ) (hp : p ∈ Icc (0:ℝ) 1)
    (h0 : p0 ∈ Icc (0:ℝ) 1) (w : Bool × Bool) :
    maskedLossGap p p0 w ∈ Icc (-(4 * |p-p0|)) (4 * |p-p0|) := by
  apply abs_le.mp
  unfold maskedLossGap
  by_cases hw : w.2 = true
  · rw [if_pos hw]
    let t : ℝ := if w.1 then 1 else 0
    have hl : t ∈ Icc (0:ℝ) 1 := by cases h : w.1 <;> norm_num [t,h]
    change |2 * ((t-p)^2-(t-p0)^2)| ≤ _
    rw [show (t-p)^2-(t-p0)^2 = (p-p0)*(p+p0-2*t) by ring, abs_mul, abs_mul]
    have H : |p+p0-2*t| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hp.1,h0.1,hl.2], by linarith [hp.2,h0.2,hl.1]⟩
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2 * (|p-p0| * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left H (abs_nonneg _)) (by norm_num)
      _ = _ := by ring
  · rw [if_neg hw, abs_zero]
    positivity

theorem maskedLossGap_subgaussian (p p0 : ℝ) (hp : p ∈ Icc (0:ℝ) 1)
    (h0 : p0 ∈ Icc (0:ℝ) 1) :
    HasSubgaussianMGF (fun w => maskedLossGap p p0 w - (p-p0)^2)
      (Real.toNNReal (16*(p-p0)^2)) ((bernoulliMeasure p0).prod fairCoin) := by
  have h := hasSubgaussianMGF_of_mem_Icc (X := maskedLossGap p p0)
      (μ := (bernoulliMeasure p0).prod fairCoin)
      (measurable_of_countable _).aemeasurable (Eventually.of_forall (maskedLossGap_range p p0 hp h0))
  rw [maskedLossGap_integral p p0 h0] at h
  convert h using 1
  apply NNReal.eq
  have h16 : 0 ≤ 16 * (p-p0)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h4 : 0 ≤ 4 * |p-p0| := mul_nonneg (by norm_num) (abs_nonneg _)
  have h8 : 0 ≤ 4 * |p-p0| - -(4*|p-p0|) := by linarith
  simp only [Real.coe_toNNReal _ h16, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs]
  rw [abs_of_nonneg h8]
  norm_num
  rw [mul_pow, sq_abs]
  norm_num

end MinimaxATE.Learnability


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

variable {X : Type*} {n : ℕ}

noncomputable abbrev ermLaw (x : Fin n → X) (p0 : X → ℝ) :=
  Measure.pi (fun i : Fin n => (bernoulliMeasure (p0 (x i))).prod fairCoin)

noncomputable def ermSqDiff (x : Fin n → X) (R : Finset (Fin n)) (p p0 : X → ℝ) :=
  ∑ i ∈ R, (p (x i) - p0 (x i))^2

noncomputable def ermMaskedGap (x : Fin n → X) (R : Finset (Fin n)) (p p0 : X → ℝ)
    (w : Fin n → Bool × Bool) :=
  ∑ i ∈ R, maskedLossGap (p (x i)) (p0 (x i)) (w i)

theorem ermRelative_tail (x : Fin n → X) (R : Finset (Fin n)) (p p0 : X → ℝ)
    (hp : ∀ i, p (x i) ∈ Icc (0:ℝ) 1) (h0 : ∀ i, p0 (x i) ∈ Icc (0:ℝ) 1)
    {L : ℝ} (hL : 0 < L) :
    let D := ermSqDiff x R p p0
    (ermLaw x p0) {w | D/2 + 16*L ≤ |ermMaskedGap x R p p0 w - D|}
      ≤ ENNReal.ofReal (2 * Real.exp (-L)) := by
  dsimp only
  let D := ermSqDiff x R p p0
  let μ (i : Fin n) := (bernoulliMeasure (p0 (x i))).prod fairCoin
  let g (i : Fin n) (w : Bool × Bool) := maskedLossGap (p (x i)) (p0 (x i)) w - (p (x i)-p0 (x i))^2
  let c (i : Fin n) := Real.toNNReal (16*(p (x i)-p0 (x i))^2)
  have hc0 (i : Fin n) : (c i : ℝ) = 16*(p (x i)-p0 (x i))^2 :=
    Real.coe_toNNReal _ (mul_nonneg (by norm_num) (sq_nonneg _))
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let E : Set (Fin n → Bool × Bool) :=
    {w | D/2 + 16*L ≤ |ermMaskedGap x R p p0 w - D|}
  change (Measure.pi μ) E ≤ _
  rcases hD.eq_or_lt with hD0 | hDp
  · have H0 (i : Fin n) (hi : i ∈ R) : p (x i) = p0 (x i) := by
      have hh := Finset.single_le_sum (f := fun j => (p (x j)-p0 (x j))^2)
        (fun j _ => sq_nonneg _) hi
      change _ ≤ D at hh
      rw [← hD0] at hh
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
    have he : E = ∅ := by
      ext w
      have he (i : Fin n) (hi : i ∈ R) : maskedLossGap (p (x i)) (p0 (x i)) (w i) = 0 := by
        rw [H0 i hi]
        simp [maskedLossGap]
      have hsum : ermMaskedGap x R p p0 w = 0 :=
        Finset.sum_eq_zero he
      simp only [E, mem_ofPred_eq, hsum, ← hD0, zero_div, zero_add, sub_zero, abs_zero, mem_empty_iff_false]
      exact iff_false_intro (not_le_of_gt (by positivity))
    rw [he, measure_empty]
    exact zero_le
  · have hg (i : Fin n) : HasSubgaussianMGF (g i) (c i) (μ i) :=
      maskedLossGap_subgaussian _ _ (hp i) (h0 i)
    have hInd : iIndepFun (fun (i : Fin n) (w : Fin n → Bool × Bool) => g i (w i)) (Measure.pi μ) :=
      iIndepFun_pi (fun i => (hg i).aemeasurable)
    have hCoord (i : Fin n) : HasSubgaussianMGF (fun w : Fin n → Bool × Bool => g i (w i))
        (c i) (Measure.pi μ) := by
      have H := measurePreserving_eval (μ := μ) i
      exact HasSubgaussianMGF.of_map H.measurable.aemeasurable (H.map_eq.symm ▸ hg i)
    have hS := HasSubgaussianMGF.sum_of_iIndepFun hInd (s := R) (fun i _ => hCoord i)
    have hT := subg_abs_tail hS (by positivity : 0 ≤ D/2 + 16*L)
    have hE : E = {w | D/2 + 16*L ≤ |∑ i ∈ R, g i (w i)|} := by
      ext w
      simp only [E, mem_ofPred_eq, g, Finset.sum_sub_distrib]
      rfl
    have hcSum : ((∑ i ∈ R, c i : ℝ≥0) : ℝ) = 16 * D := by
      push_cast
      simp_rw [hc0]
      rw [← Finset.mul_sum]
      rfl
    rw [hcSum] at hT
    have hexp : -(D/2+16*L)^2/(2*(16*D)) ≤ -L := by
      rw [neg_div, neg_le_neg_iff]
      apply (le_div_iff₀ (by positivity : 0 < 2*(16*D))).mpr
      nlinarith [sq_nonneg (D/2 - 16*L)]
    rw [hE, ← ofReal_measureReal (by finiteness : (Measure.pi μ) _ ≠ ⊤)]
    exact ENNReal.ofReal_le_ofReal (hT.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))

theorem empLossP_gap (x : Fin n → X) (R : Finset (Fin n)) (p p0 : X → ℝ)
    (w : Fin n → Bool × Bool) :
    empLossP x R w p - empLossP x R w p0 = ermMaskedGap x R p p0 w / (R.card:ℝ) := by
  unfold empLossP ermMaskedGap
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h (i : Fin n) :
     maskedLossGap (p (x i)) (p0 (x i)) (w i) =
      2 * ((if (w i).2 then ((if (w i).1 then (1:ℝ) else 0)-p (x i))^2 else 0) -
           (if (w i).2 then ((if (w i).1 then (1:ℝ) else 0)-p0 (x i))^2 else 0)) := by
    cases hb : (w i).2 <;> simp [maskedLossGap,hb]
  simp_rw [h, ← Finset.mul_sum]
  ring

end MinimaxATE.Learnability

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability
universe u

end MinimaxATE.Learnability

open MinimaxATE.Learnability
universe u

theorem solution :
  ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∀ (X : Type u) (P : Set (X → ℝ)), (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) →
    ∀ (n : ℕ) (x : Fin n → X) (R : Finset (Fin n)), R.Nonempty →
    ∀ pStar ∈ P, ∀ (s : ℝ), 0 < s →
    ∀ V : Finset (X → ℝ), (↑V : Set (X → ℝ)) ⊆ P →
      (∀ p ∈ P, ∃ v ∈ V, partLoss x R p v ≤ s ^ 2 / 4) →
    ∀ (η : ℝ), 0 < η → η < 1 →
      (Measure.pi fun i : Fin n => (MinimaxATE.Learnability.bernoulliMeasure (pStar (x i))).prod fairCoin)
          {ω | ∃ p ∈ V, (∀ q ∈ V, empLossP x R ω p ≤ empLossP x R ω q) ∧
            3 * s ^ 2 / 4 + C * (Real.log (V.card : ℝ) + Real.log (4 / η)) / (R.card : ℝ) <
              partLoss x R p pStar} ≤ ENNReal.ofReal η := by
  classical
  refine ⟨64,by norm_num,?_⟩
  intro c hc hc1 X P hP n x R hR p0 hp0 s hs V hVP hCov η hη hη1
  obtain ⟨v,hv,hvCov⟩ := hCov p0 hp0
  have hVr : 0 < (V.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨v,hv⟩
  have hV1 : 1 ≤ (V.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (show V.Nonempty from ⟨v,hv⟩)
  have hRr : 0 < (R.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hR
  let L : ℝ := Real.log (V.card:ℝ) + Real.log (4/η)
  have hL : 0 < L := add_pos_of_nonneg_of_pos (Real.log_nonneg hV1) (Real.log_pos
    ((lt_div_iff₀ hη).mpr (by linarith)))
  have pb (p : X → ℝ) (hp : p ∈ P) (i : Fin n) : p (x i) ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [(hP p hp (x i)).1], by linarith [(hP p hp (x i)).2]⟩
  let S (p : X → ℝ) : Set (Fin n → Bool × Bool) :=
    {w | ermSqDiff x R p p0 / 2 + 16 * L ≤ |ermMaskedGap x R p p0 w - ermSqDiff x R p p0|}
  have htail (p : X → ℝ) (hp : p ∈ V) :
      ermLaw x p0 (S p) ≤ ENNReal.ofReal (2*Real.exp (-L)) :=
    ermRelative_tail x R p p0 (pb p (hVP hp)) (pb p0 hp0) hL
  let E : Set (Fin n → Bool × Bool) :=
    {ω | ∃ p ∈ V, (∀ q ∈ V, empLossP x R ω p ≤ empLossP x R ω q) ∧
        3*s^2/4 + 64 * L / (R.card:ℝ) < partLoss x R p p0}
  have hsub : E ⊆ ⋃ p ∈ V, S p := by
    intro w hw
    by_contra hb
    obtain ⟨p,hp,hmin,hfail⟩ := hw
    have hg (q : X → ℝ) (hq : q ∈ V) :
        |ermMaskedGap x R q p0 w - ermSqDiff x R q p0| < ermSqDiff x R q p0 / 2 + 16*L :=
      lt_of_not_ge (fun hh => hb (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,hh⟩⟩))
    have hgP := (abs_lt.mp (hg p hp)).1
    have hgV := (abs_lt.mp (hg v hv)).2
    have hgap : ermMaskedGap x R p p0 w ≤ ermMaskedGap x R v p0 w := by
      have hh := sub_le_sub_right (hmin v hv) (empLossP x R w p0)
      rw [empLossP_gap,empLossP_gap] at hh
      exact (div_le_div_iff_of_pos_right hRr).mp hh
    have hvD : ermSqDiff x R v p0 ≤ s^2 / 4 * (R.card:ℝ) := by
      have h := hvCov
      change 1/(R.card:ℝ) * (∑ i ∈ R, (p0 (x i) - v (x i))^2) ≤ s^2/4 at h
      rw [one_div, inv_mul_eq_div] at h
      apply (div_le_iff₀ hRr).mp
      unfold ermSqDiff
      have he (i : Fin n) : (v (x i)-p0 (x i))^2 = (p0 (x i)-v (x i))^2 := by ring
      simpa only [he] using h
    have hpD : (3*s^2/4 + 64 * L / (R.card:ℝ)) * (R.card:ℝ) < ermSqDiff x R p p0 := by
      apply (lt_div_iff₀ hRr).mp
      change _ < 1 / (R.card:ℝ) * ermSqDiff x R p p0 at hfail
      simpa only [one_div, inv_mul_eq_div] using hfail
    have he : (3*s^2/4 + 64 * L / (R.card:ℝ)) * (R.card:ℝ) =
        3 * (s^2/4*(R.card:ℝ)) + 64*L := by
      field_simp [hRr.ne']
      <;> ring
    rw [he] at hpD
    linarith
  change ermLaw x p0 E ≤ _
  calc
    _ ≤ ermLaw x p0 (⋃ p ∈ V, S p) := measure_mono hsub
    _ ≤ ∑ p ∈ V, ermLaw x p0 (S p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ V, ENNReal.ofReal (2*Real.exp (-L)) :=
      Finset.sum_le_sum fun p hp => htail p hp
    _ ≤ ENNReal.ofReal η := by
      rw [Finset.sum_const, ← ENNReal.ofReal_nsmul]
      apply ENNReal.ofReal_le_ofReal
      rw [nsmul_eq_mul]
      have hMass : (V.card:ℝ) * (2*Real.exp (-L)) = η/2 := by
        dsimp only [L]
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hVr, Real.exp_log (by positivity)]
        field_simp [hVr.ne',hη.ne']
        <;> norm_num
      rw [hMass]
      linarith


#print axioms solution
