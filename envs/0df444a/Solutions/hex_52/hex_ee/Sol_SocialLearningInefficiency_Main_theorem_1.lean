-- Prove2me | solution 1 for SocialLearningInefficiency.Main.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:28:00.52548+00:00
-- url     : https://prove2.me/submissions/2fcb9d1b-2b81-4a0d-86a8-e510982c1638

import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_e6.hex_d8.Def_SocialLearningInefficiency_Main_BudgetExpenditure
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular
import Theorems.hex_46.hex_ea.Thm_SocialLearningInefficiency_Main_lemma_3
import Theorems.hex_da.hex_48.Thm_SocialLearningInefficiency_Main_lemma_1
import Theorems.hex_dc.hex_14.Thm_SocialLearningInefficiency_Main_lemma_2


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional law indexed by the state (`true = h`). -/
def law (m : Model Ω) (θ : Bool) : Measure Ω := if θ then m.highLaw else m.lowLaw

/-- Conditional CDF indexed by the state. -/
def cdf (m : Model Ω) (θ : Bool) : ℝ → ℝ := if θ then highCDF m else lowCDF m

instance law_prob (m : Model Ω) (θ : Bool) : IsProbabilityMeasure (law m θ) := by
  cases θ
  · exact m.low_probability
  · exact m.high_probability

lemma cdf_eq (m : Model Ω) (θ : Bool) (x : ℝ) :
    cdf m θ x = (law m θ {ω | m.privateBelief 0 ω ≤ x}).toReal := by
  cases θ <;> rfl

lemma iid (m : Model Ω) (θ : Bool) : ConditionallyIID (law m θ) m.privateBelief := by
  cases θ
  · exact m.iid_low
  · exact m.iid_high

lemma cdf_mono (m : Model Ω) (θ : Bool) : Monotone (cdf m θ) := by
  intro x y h
  rw [cdf_eq, cdf_eq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

lemma cdf_nonneg (m : Model Ω) (θ : Bool) (x : ℝ) : 0 ≤ cdf m θ x := by
  rw [cdf_eq]; exact ENNReal.toReal_nonneg

lemma cdf_le_one (m : Model Ω) (θ : Bool) (x : ℝ) : cdf m θ x ≤ 1 := by
  rw [cdf_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma cdf_measurable (m : Model Ω) (θ : Bool) : Measurable (cdf m θ) :=
  (cdf_mono m θ).measurable

lemma cdf_cont {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) :
    Continuous (cdf m θ) := by
  cases θ
  · exact hc.2
  · exact hc.1

lemma measure_le (m : Model Ω) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | m.privateBelief n ω ≤ x} = ENNReal.ofReal (cdf m θ x) := by
  rw [(iid m θ).2.1 n x, cdf_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma measure_lt {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | m.privateBelief n ω < x} = ENNReal.ofReal (cdf m θ x) := by
  set v := (law m θ {ω | m.privateBelief n ω < x}).toReal with hv
  have hup : v ≤ cdf m θ x := by
    have := measure_le m θ n x
    rw [hv]
    apply ENNReal.toReal_le_of_le_ofReal (cdf_nonneg _ _ _)
    rw [← this]
    exact measure_mono fun ω hω => by simp only [mem_setOf_eq] at hω ⊢; linarith
  have hlow : ∀ ε > 0, cdf m θ (x - ε) ≤ v := by
    intro ε hε
    rw [hv, ← ENNReal.toReal_ofReal (cdf_nonneg m θ (x - ε)), ← measure_le m θ n]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun ω hω => by simp only [mem_setOf_eq] at hω ⊢; linarith)
  have ht : Tendsto (fun ε => cdf m θ (x - ε)) (𝓝[>] 0) (𝓝 (cdf m θ x)) := by
    have : Tendsto (fun ε : ℝ => x - ε) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun ε : ℝ => x - ε) (𝓝 0) (𝓝 (x - 0)) :=
        ((continuous_const.sub continuous_id).tendsto (0:ℝ))
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact ((cdf_cont hc θ).tendsto x).comp this
  have hge : cdf m θ x ≤ v :=
    le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hlow ε hε)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law m θ) _), ← hv, le_antisymm hup hge]

lemma measure_ge {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | x ≤ m.privateBelief n ω} = ENNReal.ofReal (1 - cdf m θ x) := by
  have hs : {ω | x ≤ m.privateBelief n ω} = {ω | m.privateBelief n ω < x}ᶜ := by
    ext ω; simp
  rw [hs, prob_compl_eq_one_sub (measurableSet_lt ((iid m θ).1 n) measurable_const),
    measure_lt hc, ENNReal.ofReal_sub _ (cdf_nonneg _ _ _), ENNReal.ofReal_one]

/-! ### σ-algebras -/

variable {m : Model Ω} {p : DisclosurePolicy m} {τ : TransferScheme}

set_option warn.classDefReducibility false in
/-- The σ-algebra before the action at time `n`: history plus current disclosure. -/
def before (r : Process m p τ) (n : ℕ) : MeasurableSpace Ω :=
  plannerHistory p r.action n ⊔ MeasurableSpace.comap (p.socialBelief n) inferInstance

lemma history_le (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action n ≤ ‹MeasurableSpace Ω› := by
  unfold plannerHistory
  refine iSup₂_le fun k _ => sup_le ?_ ?_
  · exact (r.measurable_action k).comap_le
  · exact (p.measurable_social k).comap_le

lemma before_le (r : Process m p τ) (n : ℕ) : before r n ≤ ‹MeasurableSpace Ω› :=
  sup_le (history_le r n) (p.measurable_social n).comap_le

lemma history_le_before (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action n ≤ before r n := le_sup_left

lemma history_succ (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action (n + 1) = before r n ⊔
      MeasurableSpace.comap (r.action n) inferInstance := by
  unfold before plannerHistory
  rw [Finset.range_add_one, Finset.iSup_insert]
  rw [sup_comm, sup_assoc, sup_comm (MeasurableSpace.comap (p.socialBelief n) _)]

lemma before_le_history_succ (r : Process m p τ) (n : ℕ) :
    before r n ≤ plannerHistory p r.action (n + 1) := by
  rw [history_succ]; exact le_sup_left

lemma history_mono (r : Process m p τ) : Monotone (plannerHistory p r.action) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (history_le_before r n).trans (before_le_history_succ r n)

lemma social_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (p.socialBelief n) :=
  Measurable.of_comap_le le_sup_right

lemma action_meas_succ (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action (n + 1)] (r.action n) := by
  rw [history_succ]; exact Measurable.of_comap_le le_sup_right

lemma social_meas_succ (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action (n + 1)] (p.socialBelief n) :=
  (social_meas_before r n).mono (before_le_history_succ r n) le_rfl

lemma cutoff_meas' {mΩ : MeasurableSpace Ω} {ν : Ω → ℝ}
    (τ : TransferScheme) (n : ℕ) (hν : Measurable[mΩ] ν) :
    Measurable[mΩ] (fun ω => privateBeliefCutoff (ν ω) (τ.offer n (ν ω))) := by
  have ht := (τ.measurable_offer n).comp hν
  exact ((measurable_const.sub hν).mul (measurable_const.sub ht)).div
    ((hν.mul (measurable_const.add ht)).add ((measurable_const.sub hν).mul (measurable_const.sub ht)))

lemma cutoff_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (realizedCutoff p τ n) :=
  cutoff_meas' τ n (social_meas_before r n)

lemma indep_before (r : Process m p τ) (θ : Bool) (n : ℕ) :
    Indep (MeasurableSpace.comap (m.privateBelief n) inferInstance) (before r n) (law m θ) := by
  cases θ
  · exact r.private_independent_low n
  · exact r.private_independent_high n

/-- Core conditioning identity: the current private belief is independent of everything
measurable before the action. -/
theorem lintegral_private {β : Type*} [MeasurableSpace β] (r : Process m p τ) (θ : Bool)
    (n : ℕ) (Y : Ω → β) (hY : Measurable[before r n] Y) (F : ℝ × β → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ ω, F (m.privateBelief n ω, Y ω) ∂law m θ =
      ∫⁻ ω, ∫⁻ x, F (x, Y ω) ∂((law m θ).map (m.privateBelief n)) ∂law m θ := by
  have hYm : Measurable Y := hY.mono (before_le r n) le_rfl
  have hq : Measurable (m.privateBelief n) := (iid m θ).1 n
  have hind : IndepFun (m.privateBelief n) Y (law m θ) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_before r θ n) hY.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hq.aemeasurable
    hYm.aemeasurable).1 hind
  rw [← lintegral_map hF (hq.prodMk hYm), hmap, lintegral_prod_symm _ hF.aemeasurable,
    lintegral_map _ hYm]
  exact hF.lintegral_prod_left'

/-- The low action happens exactly when the private belief is below the cutoff. -/
lemma action_false_iff (r : Process m p τ) (n : ℕ) (ω : Ω) :
    r.action n ω = false ↔ m.privateBelief n ω < realizedCutoff p τ n ω := by
  rw [r.rational_action]; simp

lemma action_true_iff (r : Process m p τ) (n : ℕ) (ω : Ω) :
    r.action n ω = true ↔ realizedCutoff p τ n ω ≤ m.privateBelief n ω := by
  rw [r.rational_action]; simp

/-- Conditioning formula for a function of the action and of a `before`-measurable variable. -/
theorem lintegral_action {β : Type*} [MeasurableSpace β] (hc : ContinuousPrivateCDFs m)
    (r : Process m p τ) (θ : Bool) (n : ℕ) (Y : Ω → β) (hY : Measurable[before r n] Y)
    (g : Bool → β → ℝ≥0∞) (hg : ∀ b, Measurable (g b)) :
    ∫⁻ ω, g (r.action n ω) (Y ω) ∂law m θ =
      ∫⁻ ω, (ENNReal.ofReal (1 - cdf m θ (realizedCutoff p τ n ω)) * g true (Y ω) +
        ENNReal.ofReal (cdf m θ (realizedCutoff p τ n ω)) * g false (Y ω)) ∂law m θ := by
  let Z : Ω → ℝ × β := fun ω => (realizedCutoff p τ n ω, Y ω)
  have hZ : Measurable[before r n] Z := (cutoff_meas_before r n).prodMk hY
  let F : ℝ × (ℝ × β) → ℝ≥0∞ := fun z =>
    (Ici z.2.1).indicator 1 z.1 * g true z.2.2 + (Iio z.2.1).indicator 1 z.1 * g false z.2.2
  have hF : Measurable F := by
    have h1 : MeasurableSet {z : ℝ × (ℝ × β) | z.2.1 ≤ z.1} :=
      measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
    have h2 : MeasurableSet {z : ℝ × (ℝ × β) | z.1 < z.2.1} :=
      measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    have e1 : (fun z : ℝ × (ℝ × β) => (Ici z.2.1).indicator (1 : ℝ → ℝ≥0∞) z.1) =
        {z : ℝ × (ℝ × β) | z.2.1 ≤ z.1}.indicator 1 := by
      funext z; simp [Set.indicator]
    have e2 : (fun z : ℝ × (ℝ × β) => (Iio z.2.1).indicator (1 : ℝ → ℝ≥0∞) z.1) =
        {z : ℝ × (ℝ × β) | z.1 < z.2.1}.indicator 1 := by
      funext z; simp [Set.indicator]
    refine Measurable.add (Measurable.mul ?_ ((hg true).comp (measurable_snd.comp measurable_snd)))
      (Measurable.mul ?_ ((hg false).comp (measurable_snd.comp measurable_snd)))
    · rw [e1]; exact measurable_one.indicator h1
    · rw [e2]; exact measurable_one.indicator h2
  have hlhs : (fun ω => g (r.action n ω) (Y ω)) = fun ω => F (m.privateBelief n ω, Z ω) := by
    funext ω
    simp only [F, Z]
    by_cases h : realizedCutoff p τ n ω ≤ m.privateBelief n ω
    · have ha := (action_true_iff r n ω).2 h
      have h' : ¬ m.privateBelief n ω < realizedCutoff p τ n ω := not_lt.2 h
      rw [ha]; simp [Set.indicator, h, h']
    · have h' := not_le.1 h
      have ha := (action_false_iff r n ω).2 h'
      rw [ha]; simp [Set.indicator, h, h']
  rw [hlhs, lintegral_private r θ n Z hZ F hF]
  congr 1
  funext ω
  have hq : Measurable (m.privateBelief n) := (iid m θ).1 n
  simp only [F, Z]
  rw [lintegral_add_left ((measurable_one.indicator measurableSet_Ici).mul_const _),
    lintegral_mul_const _ (measurable_one.indicator measurableSet_Ici),
    lintegral_mul_const _ (measurable_one.indicator measurableSet_Iio),
    lintegral_indicator_one measurableSet_Ici, lintegral_indicator_one measurableSet_Iio,
    Measure.map_apply hq measurableSet_Ici, Measure.map_apply hq measurableSet_Iio]
  have e1 : m.privateBelief n ⁻¹' Ici (realizedCutoff p τ n ω) =
      {ω' | realizedCutoff p τ n ω ≤ m.privateBelief n ω'} := rfl
  have e2 : m.privateBelief n ⁻¹' Iio (realizedCutoff p τ n ω) =
      {ω' | m.privateBelief n ω' < realizedCutoff p τ n ω} := rfl
  rw [e1, e2, measure_ge hc, measure_lt hc]

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

/-! ### Positivity of the conditional CDFs on the open unit interval -/

/-- The four CDF values are strictly inside `(0,1)` at every interior cutoff. -/
def CDFPos (m : Model Ω) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 →
    0 < highCDF m μ ∧ 0 < lowCDF m μ ∧ highCDF m μ < 1 ∧ lowCDF m μ < 1

lemma cdfPos_of {α : ℝ} (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m) (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) : CDFPos m := by
  obtain ⟨⟨cl, Cl, δl, hcl, -, hδl, hl⟩, ⟨ch, Ch, δh, hch, -, hδh, hh⟩⟩ :=
    lemma_3 m α hcont hbayes hsymm htail
  have hpos_h : ∀ μ, 0 < μ → 0 < highCDF m μ := by
    intro μ hμ
    set q := min μ (δh / 2)
    have hq : 0 < q := lt_min hμ (by linarith)
    have h1 := (hh q hq (lt_of_le_of_lt (min_le_right _ _) (by linarith))).1
    have h2 : highCDF m q ≤ highCDF m μ := cdf_mono m true (min_le_left _ _)
    have h3 : 0 < ch * Real.rpow q (α + 1) := mul_pos hch (Real.rpow_pos_of_pos hq _)
    linarith
  have hpos_l : ∀ μ, 0 < μ → 0 < lowCDF m μ := by
    intro μ hμ
    set q := min μ (δl / 2)
    have hq : 0 < q := lt_min hμ (by linarith)
    have h1 := (hl q hq (lt_of_le_of_lt (min_le_right _ _) (by linarith))).1
    have h2 : lowCDF m q ≤ lowCDF m μ := cdf_mono m false (min_le_left _ _)
    have h3 : 0 < cl * Real.rpow q α := mul_pos hcl (Real.rpow_pos_of_pos hq _)
    linarith
  intro μ h0 h1
  have s1 := hsymm μ ⟨h0.le, h1.le⟩
  have s2 := hsymm (1 - μ) ⟨by linarith, by linarith⟩
  simp only [sub_sub_cancel] at s2
  have a := hpos_l (1 - μ) (by linarith)
  have b := hpos_h (1 - μ) (by linarith)
  exact ⟨hpos_h μ h0, hpos_l μ h0, by linarith, by linarith⟩

lemma cdf_pos (h : CDFPos m) (θ : Bool) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    0 < cdf m θ μ ∧ cdf m θ μ < 1 := by
  obtain ⟨a, b, c, d⟩ := h μ h0 h1
  cases θ
  · exact ⟨b, d⟩
  · exact ⟨a, c⟩

/-! ### The cutoff lies in `(0,1)` -/

lemma privateBeliefCutoff_mem {ν t : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (ht : |t| < 1) :
    0 < privateBeliefCutoff ν t ∧ privateBeliefCutoff ν t < 1 := by
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have a : 0 < (1 - ν) * (1 - t) := mul_pos (by linarith) (by linarith)
  have b : 0 < ν * (1 + t) := mul_pos hν0 (by linarith)
  unfold privateBeliefCutoff
  constructor
  · exact div_pos a (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

lemma cutoff_mem (r : Process m p τ) (n : ℕ) (ω : Ω) :
    0 < realizedCutoff p τ n ω ∧ realizedCutoff p τ n ω < 1 := by
  obtain ⟨h0, h1⟩ := r.social_interior n ω
  exact privateBeliefCutoff_mem h0 h1 (τ.interior_lt_one n _ h0 h1)

/-! ### Logistic function -/

/-- The logistic function. -/
def expit (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

lemma expit_logOdds {π : ℝ} (h0 : 0 < π) (h1 : π < 1) : expit (logOdds π) = π := by
  unfold expit logOdds
  have h : 0 < π / (1 - π) := div_pos h0 (by linarith)
  rw [Real.exp_log h]
  have : (1 - π) ≠ 0 := by linarith
  field_simp
  ring

lemma expit_logOdds_add {π x y : ℝ} (h0 : 0 < π) (h1 : π < 1) (hx : 0 < x) (hy : 0 < y) :
    expit (logOdds π + Real.log (x / y)) = π * x / (π * x + (1 - π) * y) := by
  unfold expit logOdds
  have h : 0 < π / (1 - π) := div_pos h0 (by linarith)
  rw [Real.exp_add, Real.exp_log h, Real.exp_log (div_pos hx hy)]
  have : (1 - π) ≠ 0 := by linarith
  have : y ≠ 0 := hy.ne'
  field_simp
  ring

lemma measurable_logOdds : Measurable logOdds := by
  unfold logOdds; fun_prop

lemma measurable_expit : Measurable expit := by
  unfold expit; fun_prop

lemma measurable_highUpdate (m : Model Ω) : Measurable (highUpdate m) := by
  unfold highUpdate
  have h1 : Measurable (highCDF m) := cdf_measurable m true
  have h2 : Measurable (lowCDF m) := cdf_measurable m false
  exact Real.measurable_log.comp ((measurable_const.sub h1).div (measurable_const.sub h2))

lemma measurable_lowUpdate (m : Model Ω) : Measurable (lowUpdate m) := by
  unfold lowUpdate
  have h1 : Measurable (highCDF m) := cdf_measurable m true
  have h2 : Measurable (lowCDF m) := cdf_measurable m false
  exact Real.measurable_log.comp (h1.div h2)

/-- The update applied after action `b` at cutoff `μ`. -/
def update (m : Model Ω) (b : Bool) (μ : ℝ) : ℝ := if b then highUpdate m μ else lowUpdate m μ

lemma measurable_update (m : Model Ω) (b : Bool) : Measurable (update m b) := by
  cases b
  · exact measurable_lowUpdate m
  · exact measurable_highUpdate m

lemma planner_succ (r : Process m p τ) (n : ℕ) (ω : Ω) :
    p.plannerBelief (n + 1) ω = expit (logOdds (p.plannerBelief n ω) +
      update m (r.action n ω) (realizedCutoff p τ n ω)) := by
  have h := r.planner_update n ω
  have e : update m (r.action n ω) (realizedCutoff p τ n ω) =
      (if r.action n ω then highUpdate m (realizedCutoff p τ n ω)
        else lowUpdate m (realizedCutoff p τ n ω)) := by
    unfold update; cases r.action n ω <;> rfl
  rw [e, ← h, expit_logOdds (r.planner_interior _ _).1 (r.planner_interior _ _).2]

/-- The planner belief is measurable with respect to the planner history. -/
theorem planner_meas_history (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action n] (p.plannerBelief n) := by
  induction n with
  | zero =>
    have : p.plannerBelief 0 = fun _ => 1 / 2 := funext r.planner_initial
    rw [this]; exact measurable_const
  | succ n ih =>
    have e : p.plannerBelief (n + 1) = fun ω => expit (logOdds (p.plannerBelief n ω) +
        update m (r.action n ω) (realizedCutoff p τ n ω)) := funext (planner_succ r n)
    rw [e]
    have hπ : Measurable[plannerHistory p r.action (n + 1)] (p.plannerBelief n) :=
      ih.mono (history_mono r (Nat.le_succ n)) le_rfl
    have hμ : Measurable[plannerHistory p r.action (n + 1)] (realizedCutoff p τ n) :=
      (cutoff_meas_before r n).mono (before_le_history_succ r n) le_rfl
    have ha := action_meas_succ r n
    have hU : Measurable[plannerHistory p r.action (n + 1)]
        (fun ω => update m (r.action n ω) (realizedCutoff p τ n ω)) := by
      have : (fun ω => update m (r.action n ω) (realizedCutoff p τ n ω)) =
          fun ω => if r.action n ω = true then highUpdate m (realizedCutoff p τ n ω)
            else lowUpdate m (realizedCutoff p τ n ω) := by
        funext ω; unfold update; cases r.action n ω <;> rfl
      rw [this]
      refine Measurable.ite ?_ ((measurable_highUpdate m).comp hμ)
        ((measurable_lowUpdate m).comp hμ)
      exact ha (measurableSet_singleton true)
    exact measurable_expit.comp ((measurable_logOdds.comp hπ).add hU)

lemma planner_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (p.plannerBelief n) :=
  (planner_meas_history r n).mono (history_le_before r n) le_rfl

/-! ### Garbling in function form -/

lemma law_garbling (r : Process m p τ) (n : ℕ) : ∃ κ : Ω → Measure ℝ,
    (∀ ω, IsProbabilityMeasure (κ ω)) ∧ Measurable[plannerHistory p r.action n] κ ∧
    ∀ θ : Bool, ∀ A : Set Ω, MeasurableSet[plannerHistory p r.action n] A →
      ∀ B : Set ℝ, MeasurableSet B →
        law m θ (A ∩ p.socialBelief n ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂law m θ := by
  obtain ⟨κ, h1, h2, h3⟩ := r.disclosure_garbling n
  refine ⟨κ, h1, h2, fun θ A hA B hB => ?_⟩
  cases θ
  · exact (h3 A hA B hB).2
  · exact (h3 A hA B hB).1

/-- If `w` is measurable with respect to the planner history, integrating `w` against the
event `ν_n ∈ B` is the same as integrating it against the garbling probability of `B`. -/
theorem lintegral_garbling (r : Process m p τ) (n : ℕ) (κ : Ω → Measure ℝ)
    (hκ : Measurable[plannerHistory p r.action n] κ)
    (hg : ∀ θ : Bool, ∀ A : Set Ω, MeasurableSet[plannerHistory p r.action n] A →
      ∀ B : Set ℝ, MeasurableSet B →
        law m θ (A ∩ p.socialBelief n ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂law m θ)
    (θ : Bool) (B : Set ℝ) (hB : MeasurableSet B) (w : Ω → ℝ≥0∞)
    (hw : Measurable[plannerHistory p r.action n] w) :
    ∫⁻ ω, (p.socialBelief n ⁻¹' B).indicator w ω ∂law m θ = ∫⁻ ω, κ ω B * w ω ∂law m θ := by
  have hle : plannerHistory p r.action n ≤ ‹MeasurableSpace Ω› := history_le r n
  have hκB : Measurable[plannerHistory p r.action n] (fun ω => κ ω B) :=
    (Measure.measurable_coe hB).comp hκ
  have hS : MeasurableSet (p.socialBelief n ⁻¹' B) := p.measurable_social n hB
  have heq : ((law m θ).restrict (p.socialBelief n ⁻¹' B)).trim hle =
      ((law m θ).withDensity (fun ω => κ ω B)).trim hle := by
    refine @Measure.ext _ (plannerHistory p r.action n) _ _ (fun A hA => ?_)
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA,
      Measure.restrict_apply (hle A hA), withDensity_apply _ (hle A hA), hg θ A hA B hB]
  rw [lintegral_indicator hS, ← lintegral_trim hle hw, heq, lintegral_trim hle hw,
    lintegral_withDensity_eq_lintegral_mul _ (hκB.mono hle le_rfl) (hw.mono hle le_rfl)]
  rfl

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

/-- Likelihood-ratio property of a weight `π` on a sub-σ-algebra `𝓜`:
`∫ f (1-π) dP_h = ∫ f π dP_ℓ` for every `𝓜`-measurable `f ≥ 0`. -/
def LR {Ω : Type*} (𝓜 : MeasurableSpace Ω) [MeasurableSpace Ω] (m : Model Ω) (π : Ω → ℝ) : Prop :=
  ∀ f : Ω → ℝ≥0∞, Measurable[𝓜] f →
    ∫⁻ ω, f ω * ENNReal.ofReal (1 - π ω) ∂m.highLaw = ∫⁻ ω, f ω * ENNReal.ofReal (π ω) ∂m.lowLaw

lemma finite_withDensity_ofReal (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hg : ∀ ω, g ω ≤ 1) : IsFiniteMeasure (μ.withDensity fun ω => ENNReal.ofReal (g ω)) := by
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂μ)
  · simp
  · exact lintegral_mono fun ω => by simpa using hg ω

/-- Passing from a generating π-system to all measurable functions. -/
theorem lr_of_generate {Ω : Type*} (𝓜 : MeasurableSpace Ω) [MeasurableSpace Ω] {m : Model Ω}
    (hle : 𝓜 ≤ ‹MeasurableSpace Ω›)
    (C : Set (Set Ω)) (hgen : 𝓜 = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (π : Ω → ℝ) (hπ : Measurable π) (hπ01 : ∀ ω, π ω ∈ Icc (0 : ℝ) 1)
    (hC : ∀ s ∈ C, ∫⁻ ω in s, ENNReal.ofReal (1 - π ω) ∂m.highLaw =
      ∫⁻ ω in s, ENNReal.ofReal (π ω) ∂m.lowLaw)
    (huniv : ∫⁻ ω, ENNReal.ofReal (1 - π ω) ∂m.highLaw = ∫⁻ ω, ENNReal.ofReal (π ω) ∂m.lowLaw) :
    LR 𝓜 m π := by
  intro f hf
  have h1 : Measurable fun ω => ENNReal.ofReal (1 - π ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hπ)
  have h2 : Measurable fun ω => ENNReal.ofReal (π ω) := ENNReal.measurable_ofReal.comp hπ
  haveI := finite_withDensity_ofReal m.highLaw (fun ω => 1 - π ω)
    (fun ω => by linarith [(hπ01 ω).1])
  haveI := finite_withDensity_ofReal m.lowLaw π (fun ω => (hπ01 ω).2)
  have heq : (m.highLaw.withDensity fun ω => ENNReal.ofReal (1 - π ω)).trim hle =
      (m.lowLaw.withDensity fun ω => ENNReal.ofReal (π ω)).trim hle := by
    refine ext_of_generate_finite (m0 := 𝓜) C hgen hpi ?_ ?_
    · intro s hs
      have hs' : MeasurableSet[𝓜] s := hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
      rw [trim_measurableSet_eq hle hs', trim_measurableSet_eq hle hs',
        withDensity_apply _ (hle s hs'), withDensity_apply _ (hle s hs')]
      exact hC s hs
    · rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ 𝓜),
        trim_measurableSet_eq hle (@MeasurableSet.univ _ 𝓜),
        withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, Measure.restrict_univ]
      exact huniv
  have hfm : Measurable f := hf.mono hle le_rfl
  calc ∫⁻ ω, f ω * ENNReal.ofReal (1 - π ω) ∂m.highLaw
      = ∫⁻ ω, f ω ∂(m.highLaw.withDensity fun ω => ENNReal.ofReal (1 - π ω)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h1 hfm]
        exact lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ ω, f ω ∂((m.highLaw.withDensity fun ω => ENNReal.ofReal (1 - π ω)).trim hle) :=
        (lintegral_trim hle hf).symm
    _ = ∫⁻ ω, f ω ∂((m.lowLaw.withDensity fun ω => ENNReal.ofReal (π ω)).trim hle) := by
        rw [heq]
    _ = ∫⁻ ω, f ω ∂(m.lowLaw.withDensity fun ω => ENNReal.ofReal (π ω)) := lintegral_trim hle hf
    _ = ∫⁻ ω, f ω * ENNReal.ofReal (π ω) ∂m.lowLaw := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h2 hfm]
        exact lintegral_congr fun ω => mul_comm _ _

lemma planner_meas (r : Process m p τ) (n : ℕ) : Measurable (p.plannerBelief n) :=
  p.measurable_planner n

lemma planner_mem (n : ℕ) (ω : Ω) : p.plannerBelief n ω ∈ Icc (0 : ℝ) 1 := p.planner_range n ω

/-- Base case. -/
theorem lr_zero (r : Process m p τ) : LR (plannerHistory p r.action 0) m (p.plannerBelief 0) := by
  have h0 : plannerHistory p r.action 0 = MeasurableSpace.generateFrom ∅ := by
    rw [MeasurableSpace.generateFrom_empty]; simp [plannerHistory]
  refine lr_of_generate _ (history_le r 0) ∅ h0 (by simp [IsPiSystem]) _ (p.measurable_planner 0)
    (planner_mem 0) (by simp) ?_
  have e : ∀ ω, p.plannerBelief 0 ω = 1 / 2 := r.planner_initial
  simp only [e]
  norm_num

/-- Step: from the history to the history plus the current disclosure. -/
theorem lr_before (r : Process m p τ) (n : ℕ)
    (h : LR (plannerHistory p r.action n) m (p.plannerBelief n)) :
    LR (before r n) m (p.plannerBelief n) := by
  obtain ⟨κ, -, hκ, hg⟩ := law_garbling r n
  let C : Set (Set Ω) := {s | ∃ G B, MeasurableSet[plannerHistory p r.action n] G ∧
    MeasurableSet B ∧ s = G ∩ p.socialBelief n ⁻¹' B}
  have hpi : IsPiSystem C := by
    rintro s ⟨G, B, hG, hB, rfl⟩ t ⟨G', B', hG', hB', rfl⟩ -
    refine ⟨G ∩ G', B ∩ B', hG.inter hG', hB.inter hB', ?_⟩
    ext ω; simp only [mem_inter_iff, mem_preimage]; tauto
  have hgen : before r n = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le (fun G hG => MeasurableSpace.measurableSet_generateFrom
        ⟨G, univ, hG, MeasurableSet.univ, by simp⟩) ?_
      intro s hs
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, B, MeasurableSet.univ, hB, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨G, B, hG, hB, rfl⟩
      exact (history_le_before r n G hG).inter ((social_meas_before r n) hB)
  have hπH := planner_meas_history r n
  refine lr_of_generate _ (before_le r n) C hgen hpi _ (p.measurable_planner n)
    (planner_mem n) ?_ ?_
  · rintro s ⟨G, B, hG, hB, rfl⟩
    have key : ∀ (θ : Bool) (w : Ω → ℝ≥0∞), Measurable[plannerHistory p r.action n] w →
        ∫⁻ ω in G ∩ p.socialBelief n ⁻¹' B, w ω ∂law m θ =
          ∫⁻ ω, G.indicator (fun ω => κ ω B) ω * w ω ∂law m θ := by
      intro θ w hw
      have hGm : MeasurableSet G := history_le r n G hG
      rw [← lintegral_indicator (hGm.inter (p.measurable_social n hB)),
        Set.inter_comm G, ← Set.indicator_indicator]
      rw [lintegral_garbling r n κ hκ hg θ B hB _ ((hw.indicator hG))]
      apply lintegral_congr; intro ω
      by_cases hω : ω ∈ G <;> simp [hω]
    have hw1 : Measurable[plannerHistory p r.action n]
        (fun ω => ENNReal.ofReal (1 - p.plannerBelief n ω)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hπH)
    have hw2 : Measurable[plannerHistory p r.action n]
        (fun ω => ENNReal.ofReal (p.plannerBelief n ω)) := ENNReal.measurable_ofReal.comp hπH
    have k1 := key true _ hw1
    have k2 := key false _ hw2
    simp only [law, if_true, Bool.false_eq_true, if_false] at k1 k2
    rw [k1, k2]
    exact h _ (((Measure.measurable_coe hB).comp hκ).indicator hG)
  · simpa using h 1 measurable_const

/-- The ratio `XY/(πX+(1-π)Y)` appearing in the Bayes update. -/
def kRatio (X Y π : ℝ) : ℝ := X * Y / (π * X + (1 - π) * Y)

lemma bayes_alg_h {π X Y : ℝ} (h0 : 0 < π) (h1 : π < 1) (hX : 0 < X) (hY : 0 < Y) :
    ENNReal.ofReal X * ENNReal.ofReal (1 - expit (logOdds π + Real.log (X / Y))) =
      ENNReal.ofReal (kRatio X Y π) * ENNReal.ofReal (1 - π) := by
  rw [expit_logOdds_add h0 h1 hX hY]
  have hD : 0 < π * X + (1 - π) * Y := by nlinarith
  have e : 1 - π * X / (π * X + (1 - π) * Y) = (1 - π) * Y / (π * X + (1 - π) * Y) := by
    field_simp; ring
  rw [e, ← ENNReal.ofReal_mul hX.le, ← ENNReal.ofReal_mul (by unfold kRatio; positivity)]
  congr 1
  unfold kRatio
  field_simp

lemma bayes_alg_l {π X Y : ℝ} (h0 : 0 < π) (h1 : π < 1) (hX : 0 < X) (hY : 0 < Y) :
    ENNReal.ofReal Y * ENNReal.ofReal (expit (logOdds π + Real.log (X / Y))) =
      ENNReal.ofReal (kRatio X Y π) * ENNReal.ofReal π := by
  rw [expit_logOdds_add h0 h1 hX hY]
  have hD : 0 < π * X + (1 - π) * Y := by nlinarith
  rw [← ENNReal.ofReal_mul hY.le, ← ENNReal.ofReal_mul (by unfold kRatio; positivity)]
  congr 1
  unfold kRatio
  field_simp

/-- Step: from history plus disclosure to the next history. -/
theorem lr_succ (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ) (n : ℕ)
    (h : LR (before r n) m (p.plannerBelief n)) :
    LR (plannerHistory p r.action (n + 1)) m (p.plannerBelief (n + 1)) := by
  let C : Set (Set Ω) := {s | ∃ G S, MeasurableSet[before r n] G ∧ s = G ∩ r.action n ⁻¹' S}
  have hpi : IsPiSystem C := by
    rintro s ⟨G, S, hG, rfl⟩ t ⟨G', S', hG', rfl⟩ -
    refine ⟨G ∩ G', S ∩ S', hG.inter hG', ?_⟩
    ext ω; simp only [mem_inter_iff, mem_preimage]; tauto
  have hgen : plannerHistory p r.action (n + 1) = MeasurableSpace.generateFrom C := by
    rw [history_succ]
    apply le_antisymm
    · refine sup_le (fun G hG => MeasurableSpace.measurableSet_generateFrom
        ⟨G, univ, hG, by rw [Set.preimage_univ, Set.inter_univ]⟩) ?_
      intro s hs
      obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ, S, MeasurableSet.univ, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨G, S, hG, rfl⟩
      refine MeasurableSet.inter (le_sup_left (a := before r n) G hG) ?_
      exact le_sup_right (b := MeasurableSpace.comap (r.action n) inferInstance) _
        ⟨S, MeasurableSet.of_discrete, rfl⟩
  let Φ : ℝ → Bool → ℝ → ℝ := fun π b μ => expit (logOdds π + update m b μ)
  have hΦ : ∀ b, Measurable fun y : ℝ × ℝ => Φ y.1 b y.2 := fun b =>
    measurable_expit.comp ((measurable_logOdds.comp measurable_fst).add
      ((measurable_update m b).comp measurable_snd))
  have hC : ∀ s ∈ C, ∫⁻ ω in s, ENNReal.ofReal (1 - p.plannerBelief (n + 1) ω) ∂m.highLaw =
      ∫⁻ ω in s, ENNReal.ofReal (p.plannerBelief (n + 1) ω) ∂m.lowLaw := by
    rintro s ⟨G, S, hG, rfl⟩
    have hGm : MeasurableSet G := before_le r n G hG
    have hSm : MeasurableSet (G ∩ r.action n ⁻¹' S) :=
      hGm.inter (r.measurable_action n MeasurableSet.of_discrete)
    let w : Ω → ℝ≥0∞ := G.indicator 1
    have hw : Measurable[before r n] w :=
      (measurable_const : Measurable[before r n] (fun _ : Ω => (1 : ℝ≥0∞))).indicator hG
    let Y : Ω → ℝ≥0∞ × ℝ × ℝ := fun ω => (w ω, p.plannerBelief n ω, realizedCutoff p τ n ω)
    have hY : Measurable[before r n] Y :=
      hw.prodMk ((planner_meas_before r n).prodMk (cutoff_meas_before r n))
    let gh : Bool → ℝ≥0∞ × ℝ × ℝ → ℝ≥0∞ := fun b y =>
      y.1 * S.indicator 1 b * ENNReal.ofReal (1 - Φ y.2.1 b y.2.2)
    let gl : Bool → ℝ≥0∞ × ℝ × ℝ → ℝ≥0∞ := fun b y =>
      y.1 * S.indicator 1 b * ENNReal.ofReal (Φ y.2.1 b y.2.2)
    have hgh : ∀ b, Measurable (gh b) := fun b =>
      (measurable_fst.mul measurable_const).mul (ENNReal.measurable_ofReal.comp
        (measurable_const.sub ((hΦ b).comp measurable_snd)))
    have hgl : ∀ b, Measurable (gl b) := fun b =>
      (measurable_fst.mul measurable_const).mul (ENNReal.measurable_ofReal.comp
        ((hΦ b).comp measurable_snd))
    have hind : ∀ (f : ℝ → ℝ≥0∞) (ω : Ω), (G ∩ r.action n ⁻¹' S).indicator
        (fun ω => f (p.plannerBelief (n + 1) ω)) ω =
        w ω * S.indicator 1 (r.action n ω) *
          f (Φ (p.plannerBelief n ω) (r.action n ω) (realizedCutoff p τ n ω)) := by
      intro f ω
      have e := planner_succ r n ω
      by_cases h1 : ω ∈ G <;> by_cases h2 : r.action n ω ∈ S <;>
        simp [w, Set.indicator, h1, h2, e, Φ]
    have eh : ∫⁻ ω in G ∩ r.action n ⁻¹' S, ENNReal.ofReal (1 - p.plannerBelief (n + 1) ω)
        ∂m.highLaw = ∫⁻ ω, gh (r.action n ω) (Y ω) ∂law m true := by
      rw [← lintegral_indicator hSm]
      exact lintegral_congr fun ω => hind (fun x => ENNReal.ofReal (1 - x)) ω
    have el : ∫⁻ ω in G ∩ r.action n ⁻¹' S, ENNReal.ofReal (p.plannerBelief (n + 1) ω)
        ∂m.lowLaw = ∫⁻ ω, gl (r.action n ω) (Y ω) ∂law m false := by
      rw [← lintegral_indicator hSm]
      exact lintegral_congr fun ω => hind (fun x => ENNReal.ofReal x) ω
    rw [eh, el, lintegral_action hc r true n Y hY gh hgh,
      lintegral_action hc r false n Y hY gl hgl]
    let K : Ω → ℝ≥0∞ := fun ω => w ω *
      (S.indicator 1 true * ENNReal.ofReal (kRatio (1 - highCDF m (realizedCutoff p τ n ω))
        (1 - lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω)) +
      S.indicator 1 false * ENNReal.ofReal (kRatio (highCDF m (realizedCutoff p τ n ω))
        (lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω)))
    have hK : Measurable[before r n] K := by
      have hF1 : Measurable (highCDF m) := cdf_measurable m true
      have hF2 : Measurable (lowCDF m) := cdf_measurable m false
      have hμ := cutoff_meas_before r n
      have hπ := planner_meas_before r n
      have hk : Measurable fun z : ℝ × ℝ × ℝ => kRatio z.1 z.2.1 z.2.2 := by
        unfold kRatio; fun_prop
      have k1 : Measurable[before r n] fun ω => kRatio (1 - highCDF m (realizedCutoff p τ n ω))
          (1 - lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω) :=
        hk.comp ((measurable_const.sub (hF1.comp hμ)).prodMk
          ((measurable_const.sub (hF2.comp hμ)).prodMk hπ))
      have k2 : Measurable[before r n] fun ω => kRatio (highCDF m (realizedCutoff p τ n ω))
          (lowCDF m (realizedCutoff p τ n ω)) (p.plannerBelief n ω) :=
        hk.comp ((hF1.comp hμ).prodMk ((hF2.comp hμ).prodMk hπ))
      exact hw.mul ((measurable_const.mul (ENNReal.measurable_ofReal.comp k1)).add
        (measurable_const.mul (ENNReal.measurable_ofReal.comp k2)))
    have ph : ∀ ω, ENNReal.ofReal (1 - cdf m true (realizedCutoff p τ n ω)) * gh true (Y ω) +
        ENNReal.ofReal (cdf m true (realizedCutoff p τ n ω)) * gh false (Y ω) =
        K ω * ENNReal.ofReal (1 - p.plannerBelief n ω) := by
      intro ω
      obtain ⟨μ0, μ1⟩ := cutoff_mem r n ω
      obtain ⟨a, b, c, d⟩ := hpos _ μ0 μ1
      obtain ⟨π0, π1⟩ := r.planner_interior n ω
      have A := bayes_alg_h π0 π1 (sub_pos.2 c) (sub_pos.2 d)
      have B := bayes_alg_h π0 π1 a b
      simp only [gh, Y, Φ, update, cdf, if_true, Bool.false_eq_true, if_false, highUpdate,
        lowUpdate, K] at A B ⊢
      calc _ = w ω * S.indicator 1 true * (ENNReal.ofReal (1 - highCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (1 - expit (logOdds (p.plannerBelief n ω) + Real.log
              ((1 - highCDF m (realizedCutoff p τ n ω)) / (1 - lowCDF m (realizedCutoff p τ n ω))))))
            + w ω * S.indicator 1 false * (ENNReal.ofReal (highCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (1 - expit (logOdds (p.plannerBelief n ω) + Real.log
              (highCDF m (realizedCutoff p τ n ω) / lowCDF m (realizedCutoff p τ n ω))))) := by ring
        _ = _ := by rw [A, B]; ring
    have pl : ∀ ω, ENNReal.ofReal (1 - cdf m false (realizedCutoff p τ n ω)) * gl true (Y ω) +
        ENNReal.ofReal (cdf m false (realizedCutoff p τ n ω)) * gl false (Y ω) =
        K ω * ENNReal.ofReal (p.plannerBelief n ω) := by
      intro ω
      obtain ⟨μ0, μ1⟩ := cutoff_mem r n ω
      obtain ⟨a, b, c, d⟩ := hpos _ μ0 μ1
      obtain ⟨π0, π1⟩ := r.planner_interior n ω
      have A := bayes_alg_l π0 π1 (sub_pos.2 c) (sub_pos.2 d)
      have B := bayes_alg_l π0 π1 a b
      simp only [gl, Y, Φ, update, cdf, if_true, Bool.false_eq_true, if_false, highUpdate,
        lowUpdate, K] at A B ⊢
      calc _ = w ω * S.indicator 1 true * (ENNReal.ofReal (1 - lowCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (expit (logOdds (p.plannerBelief n ω) + Real.log
              ((1 - highCDF m (realizedCutoff p τ n ω)) / (1 - lowCDF m (realizedCutoff p τ n ω))))))
            + w ω * S.indicator 1 false * (ENNReal.ofReal (lowCDF m (realizedCutoff p τ n ω)) *
            ENNReal.ofReal (expit (logOdds (p.plannerBelief n ω) + Real.log
              (highCDF m (realizedCutoff p τ n ω) / lowCDF m (realizedCutoff p τ n ω))))) := by ring
        _ = _ := by rw [A, B]; ring
    rw [lintegral_congr ph, lintegral_congr pl]
    exact h K hK
  refine lr_of_generate _ (history_le r (n + 1)) C hgen hpi _ (p.measurable_planner (n + 1))
    (planner_mem (n + 1)) hC ?_
  have := hC univ ⟨univ, univ, MeasurableSet.univ, by rw [Set.preimage_univ, Set.inter_univ]⟩
  simpa using this

/-- The likelihood-ratio identity at every time, on the history and on history plus disclosure. -/
theorem lr_all (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ) (n : ℕ) :
    LR (plannerHistory p r.action n) m (p.plannerBelief n) ∧
      LR (before r n) m (p.plannerBelief n) := by
  induction n with
  | zero => exact ⟨lr_zero r, lr_before r 0 (lr_zero r)⟩
  | succ n ih =>
    have h := lr_succ hpos hc r n ih.2
    exact ⟨h, lr_before r (n + 1) h⟩

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

lemma lintegral_prior (m : Model Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂priorLaw m = 2⁻¹ * (∫⁻ ω, f ω ∂m.highLaw + ∫⁻ ω, f ω ∂m.lowLaw) := by
  rw [priorLaw, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul]

instance prior_prob (m : Model Ω) : IsProbabilityMeasure (priorLaw m) := by
  constructor
  simp [priorLaw, measure_univ]
  exact ENNReal.inv_two_add_inv_two

lemma ofReal_add_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ENNReal.ofReal x + ENNReal.ofReal (1 - x) = 1 := by
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

/-- Bayes plausibility, complementary form. -/
lemma bp_compl (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.plannerBelief n ω) ∂priorLaw m =
      ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.socialBelief n ω) ∂priorLaw m := by
  have hS : MeasurableSet (p.socialBelief n ⁻¹' A) := p.measurable_social n hA
  have hb := p.bayes_plausible n A hA
  have e1 : ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (p.plannerBelief n ω) ∂priorLaw m +
      ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.plannerBelief n ω) ∂priorLaw m =
      priorLaw m (p.socialBelief n ⁻¹' A) := by
    rw [← lintegral_add_left (f := fun ω => ENNReal.ofReal (p.plannerBelief n ω))
      (ENNReal.measurable_ofReal.comp (p.measurable_planner n))]
    rw [← setLIntegral_one]
    apply setLIntegral_congr_fun hS
    intro ω _
    exact ofReal_add_one_sub (p.planner_range n ω).1 (p.planner_range n ω).2
  have e2 : ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m +
      ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (1 - p.socialBelief n ω) ∂priorLaw m =
      priorLaw m (p.socialBelief n ⁻¹' A) := by
    rw [← lintegral_add_left (f := fun ω => ENNReal.ofReal (p.socialBelief n ω))
      (ENNReal.measurable_ofReal.comp (p.measurable_social n))]
    rw [← setLIntegral_one]
    apply setLIntegral_congr_fun hS
    intro ω _
    exact ofReal_add_one_sub (p.social_range n ω).1 (p.social_range n ω).2
  have hfin : ∫⁻ ω in p.socialBelief n ⁻¹' A, ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m
      ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := priorLaw m (p.socialBelief n ⁻¹' A)) (measure_ne_top _ _)
    rw [← e2]; exact le_self_add
  rw [hb, ← e2] at e1
  exact (ENNReal.add_right_inj hfin).1 e1

/-- The law of the disclosed social belief under each state: densities `2ν` and `2(1-ν)`
with respect to the uniform-prior law. -/
theorem social_posterior (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (n : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    m.highLaw (p.socialBelief n ⁻¹' B) =
        2 * ∫⁻ ω in p.socialBelief n ⁻¹' B, ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m ∧
      m.lowLaw (p.socialBelief n ⁻¹' B) =
        2 * ∫⁻ ω in p.socialBelief n ⁻¹' B, ENNReal.ofReal (1 - p.socialBelief n ω) ∂priorLaw m := by
  set S := p.socialBelief n ⁻¹' B
  have hS : MeasurableSet S := p.measurable_social n hB
  have hSb : Measurable[before r n] (S.indicator (1 : Ω → ℝ≥0∞)) :=
    (measurable_const : Measurable[before r n] (fun _ : Ω => (1 : ℝ≥0∞))).indicator
      ((social_meas_before r n) hB)
  have hlr := (lr_all hpos hc r n).2 _ hSb
  have conv : ∀ (μ : Measure Ω) (g : Ω → ℝ≥0∞), ∫⁻ ω, S.indicator 1 ω * g ω ∂μ =
      ∫⁻ ω in S, g ω ∂μ := by
    intro μ g
    rw [← lintegral_indicator hS]
    apply lintegral_congr; intro ω
    by_cases h : ω ∈ S <;> simp [h]
  rw [conv, conv] at hlr
  have hπ := p.measurable_planner n
  have m1 : Measurable fun ω => ENNReal.ofReal (p.plannerBelief n ω) :=
    ENNReal.measurable_ofReal.comp hπ
  have m2 : Measurable fun ω => ENNReal.ofReal (1 - p.plannerBelief n ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hπ)
  have split : ∀ μ : Measure Ω, μ S = ∫⁻ ω in S, ENNReal.ofReal (p.plannerBelief n ω) ∂μ +
      ∫⁻ ω in S, ENNReal.ofReal (1 - p.plannerBelief n ω) ∂μ := by
    intro μ
    rw [← lintegral_add_left m1, ← setLIntegral_one]
    apply setLIntegral_congr_fun hS
    intro ω _
    exact (ofReal_add_one_sub (p.planner_range n ω).1 (p.planner_range n ω).2).symm
  have prior_set : ∀ g : Ω → ℝ≥0∞, ∫⁻ ω in S, g ω ∂priorLaw m =
      2⁻¹ * (∫⁻ ω in S, g ω ∂m.highLaw + ∫⁻ ω in S, g ω ∂m.lowLaw) := by
    intro g
    rw [priorLaw, Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_add,
      lintegral_add_measure, smul_eq_mul]
  have two : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  constructor
  · rw [← p.bayes_plausible n B hB, prior_set, ← mul_assoc, two, one_mul, split, hlr, add_comm]
  · rw [← bp_compl n B hB, prior_set, ← mul_assoc, two, one_mul, split, ← hlr, add_comm]

/-- Function form: the state laws of `ν_n` have densities `2ν` and `2(1-ν)`. -/
theorem social_posterior_lintegral (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m)
    (r : Process m p τ) (n : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (p.socialBelief n ω) ∂m.highLaw =
        ∫⁻ ω, g (p.socialBelief n ω) * (2 * ENNReal.ofReal (p.socialBelief n ω)) ∂priorLaw m ∧
      ∫⁻ ω, g (p.socialBelief n ω) ∂m.lowLaw =
        ∫⁻ ω, g (p.socialBelief n ω) * (2 * ENNReal.ofReal (1 - p.socialBelief n ω))
          ∂priorLaw m := by
  have hν := p.measurable_social n
  have d1 : Measurable fun x : ℝ => 2 * ENNReal.ofReal x :=
    measurable_const.mul ENNReal.measurable_ofReal
  have d2 : Measurable fun x : ℝ => 2 * ENNReal.ofReal (1 - x) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id))
  have eh : m.highLaw.map (p.socialBelief n) =
      ((priorLaw m).map (p.socialBelief n)).withDensity (fun x => 2 * ENNReal.ofReal x) := by
    ext B hB
    rw [Measure.map_apply hν hB, withDensity_apply _ hB, setLIntegral_map hB d1 hν,
      lintegral_const_mul (f := fun ω => ENNReal.ofReal (p.socialBelief n ω)) _
        (ENNReal.measurable_ofReal.comp hν)]
    exact (social_posterior hpos hc r n B hB).1
  have el : m.lowLaw.map (p.socialBelief n) =
      ((priorLaw m).map (p.socialBelief n)).withDensity (fun x => 2 * ENNReal.ofReal (1 - x)) := by
    ext B hB
    rw [Measure.map_apply hν hB, withDensity_apply _ hB, setLIntegral_map hB d2 hν,
      lintegral_const_mul (f := fun ω => ENNReal.ofReal (1 - p.socialBelief n ω)) _
        (ENNReal.measurable_ofReal.comp (measurable_const.sub hν))]
    exact (social_posterior hpos hc r n B hB).2
  constructor
  · rw [← lintegral_map hg hν, eh, lintegral_withDensity_eq_lintegral_mul _ d1 hg,
      lintegral_map (d1.mul hg) hν]
    exact lintegral_congr fun ω => mul_comm _ _
  · rw [← lintegral_map hg hν, el, lintegral_withDensity_eq_lintegral_mul _ d2 hg,
      lintegral_map (d2.mul hg) hν]
    exact lintegral_congr fun ω => mul_comm _ _

/-- The prior integral of a function of `ν_n`, weighted by the two state laws. -/
theorem prior_split_social (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (n : ℕ) (gh gl : ℝ → ℝ≥0∞) (hgh : Measurable gh) (hgl : Measurable gl) :
    2⁻¹ * (∫⁻ ω, gh (p.socialBelief n ω) ∂m.highLaw + ∫⁻ ω, gl (p.socialBelief n ω) ∂m.lowLaw) =
      ∫⁻ ω, (gh (p.socialBelief n ω) * ENNReal.ofReal (p.socialBelief n ω) +
        gl (p.socialBelief n ω) * ENNReal.ofReal (1 - p.socialBelief n ω)) ∂priorLaw m := by
  rw [(social_posterior_lintegral hpos hc r n gh hgh).1,
    (social_posterior_lintegral hpos hc r n gl hgl).2]
  have hν := p.measurable_social n
  have a1 : Measurable fun ω => gh (p.socialBelief n ω) * ENNReal.ofReal (p.socialBelief n ω) :=
    (hgh.comp hν).mul (ENNReal.measurable_ofReal.comp hν)
  have a2 : Measurable fun ω => gl (p.socialBelief n ω) * ENNReal.ofReal (1 - p.socialBelief n ω) :=
    (hgl.comp hν).mul (ENNReal.measurable_ofReal.comp (measurable_const.sub hν))
  have r1 : ∫⁻ ω, gh (p.socialBelief n ω) * (2 * ENNReal.ofReal (p.socialBelief n ω)) ∂priorLaw m
      = 2 * ∫⁻ ω, gh (p.socialBelief n ω) * ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m := by
    rw [← lintegral_const_mul _ a1]; congr 1; funext ω; ring
  have r2 : ∫⁻ ω, gl (p.socialBelief n ω) * (2 * ENNReal.ofReal (1 - p.socialBelief n ω))
      ∂priorLaw m = 2 * ∫⁻ ω, gl (p.socialBelief n ω) * ENNReal.ofReal (1 - p.socialBelief n ω)
      ∂priorLaw m := by
    rw [← lintegral_const_mul _ a2]; congr 1; funext ω; ring
  rw [r1, r2, lintegral_add_left a1, ← mul_add, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The pre-signal mistake probability dominates `E[min(ν, 1-ν)]`. -/
theorem preSignal_ge_min (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (min (p.socialBelief n ω) (1 - p.socialBelief n ω)) ∂priorLaw m ≤
      preSignalMistakeProbability m p τ n := by
  let Bt : Set ℝ := {x | privateBeliefCutoff x (τ.offer n x) ≤ 1 / 2}
  have hBt : MeasurableSet Bt :=
    measurableSet_le (cutoff_meas' τ n measurable_id) measurable_const
  have eT : {ω | preSignalAction p τ n ω = true} = p.socialBelief n ⁻¹' Bt := by
    ext ω; simp [preSignalAction, realizedCutoff, Bt]
  have eF : {ω | preSignalAction p τ n ω = false} = p.socialBelief n ⁻¹' Btᶜ := by
    ext ω; simp [preSignalAction, realizedCutoff, Bt]
  unfold preSignalMistakeProbability
  rw [eT, eF, (social_posterior hpos hc r n _ hBt.compl).1, (social_posterior hpos hc r n _ hBt).2]
  rw [← mul_add, mul_div_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hν := p.measurable_social n
  rw [← lintegral_indicator (hν hBt.compl), ← lintegral_indicator (hν hBt),
    ← lintegral_add_left (Measurable.indicator (f := fun ω => ENNReal.ofReal (p.socialBelief n ω))
      (ENNReal.measurable_ofReal.comp hν) (hν hBt.compl))]
  apply lintegral_mono; intro ω
  simp only
  by_cases h : p.socialBelief n ω ∈ Bt
  · have h' : ω ∉ p.socialBelief n ⁻¹' Btᶜ := by simpa using h
    have h'' : ω ∈ p.socialBelief n ⁻¹' Bt := h
    rw [Set.indicator_of_notMem h', Set.indicator_of_mem h'', zero_add]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  · have h' : ω ∈ p.socialBelief n ⁻¹' Btᶜ := by simpa using h
    have h'' : ω ∉ p.socialBelief n ⁻¹' Bt := h
    rw [Set.indicator_of_mem h', Set.indicator_of_notMem h'', add_zero]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

/-- Jensen step via Bayes plausibility: the planner's mistake probability is at most the
zero-transfer pre-signal mistake probability of the agent. -/
lemma min_planner_le (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (min (p.plannerBelief n ω) (1 - p.plannerBelief n ω)) ∂priorLaw m ≤
      ∫⁻ ω, ENNReal.ofReal (min (p.socialBelief n ω) (1 - p.socialBelief n ω)) ∂priorLaw m := by
  let A : Set ℝ := Iic (1 / 2)
  have hA : MeasurableSet A := measurableSet_Iic
  have hν := p.measurable_social n
  have hπ := p.measurable_planner n
  set S := p.socialBelief n ⁻¹' A
  have hS : MeasurableSet S := hν hA
  have hSc : Sᶜ = p.socialBelief n ⁻¹' Aᶜ := rfl
  have m1 : Measurable fun ω => ENNReal.ofReal (p.plannerBelief n ω) :=
    ENNReal.measurable_ofReal.comp hπ
  have m3 : Measurable fun ω => ENNReal.ofReal (p.socialBelief n ω) :=
    ENNReal.measurable_ofReal.comp hν
  calc _ ≤ ∫⁻ ω, (S.indicator (fun ω => ENNReal.ofReal (p.plannerBelief n ω)) ω +
        Sᶜ.indicator (fun ω => ENNReal.ofReal (1 - p.plannerBelief n ω)) ω) ∂priorLaw m := by
        apply lintegral_mono; intro ω
        simp only
        by_cases h : ω ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h), add_zero]
          exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
        · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (by simpa using h), zero_add]
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ∫⁻ ω in S, ENNReal.ofReal (p.plannerBelief n ω) ∂priorLaw m +
        ∫⁻ ω in Sᶜ, ENNReal.ofReal (1 - p.plannerBelief n ω) ∂priorLaw m := by
        rw [lintegral_add_left (m1.indicator hS), lintegral_indicator hS,
          lintegral_indicator hS.compl]
    _ = ∫⁻ ω in S, ENNReal.ofReal (p.socialBelief n ω) ∂priorLaw m +
        ∫⁻ ω in Sᶜ, ENNReal.ofReal (1 - p.socialBelief n ω) ∂priorLaw m := by
        rw [p.bayes_plausible n A hA, hSc, bp_compl n Aᶜ hA.compl]
    _ = ∫⁻ ω, (S.indicator (fun ω => ENNReal.ofReal (p.socialBelief n ω)) ω +
        Sᶜ.indicator (fun ω => ENNReal.ofReal (1 - p.socialBelief n ω)) ω) ∂priorLaw m := by
        rw [lintegral_add_left (m3.indicator hS), lintegral_indicator hS,
          lintegral_indicator hS.compl]
    _ = _ := by
        apply lintegral_congr; intro ω
        by_cases h : ω ∈ S
        · have h' : p.socialBelief n ω ≤ 1 / 2 := h
          rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h), add_zero,
            min_eq_left (by linarith)]
        · have h' : ¬ p.socialBelief n ω ≤ 1 / 2 := h
          rw [Set.indicator_of_notMem h, Set.indicator_of_mem (by simpa using h), zero_add,
            min_eq_right (by linarith)]

lemma min_ge_of_logOdds {π K : ℝ} (h0 : 0 < π) (h1 : π < 1) (hK : |logOdds π| ≤ K) :
    1 / (1 + Real.exp K) ≤ min π (1 - π) := by
  obtain ⟨hK1, hK2⟩ := abs_le.1 hK
  have h1π : 0 < 1 - π := by linarith
  have hr : 0 < π / (1 - π) := div_pos h0 h1π
  unfold logOdds at hK1 hK2
  have u : π / (1 - π) ≤ Real.exp K := (Real.log_le_iff_le_exp hr).1 hK2
  have l : Real.exp (-K) ≤ π / (1 - π) := (Real.le_log_iff_exp_le hr).1 hK1
  rw [div_le_iff₀ h1π] at u
  rw [le_div_iff₀ h1π] at l
  have he : 0 < Real.exp K := Real.exp_pos K
  have hen : Real.exp (-K) * Real.exp K = 1 := by rw [← Real.exp_add]; simp
  apply le_min
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma logOdds_telescope (T d : ℕ) (ω : Ω) :
    |logOdds (p.plannerBelief (T + d) ω)| ≤ |logOdds (p.plannerBelief T ω)| +
      ∑ i ∈ Finset.range d, absLogIncrement p (T + i) ω := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have : |logOdds (p.plannerBelief (T + (d + 1)) ω)| ≤ |logOdds (p.plannerBelief (T + d) ω)| +
        absLogIncrement p (T + d) ω := by
      unfold absLogIncrement
      rw [show T + (d + 1) = T + d + 1 by ring]
      have := abs_sub_abs_le_abs_sub (logOdds (p.plannerBelief (T + d + 1) ω))
        (logOdds (p.plannerBelief (T + d) ω))
      linarith
    linarith

lemma measurable_absLogIncrement (n : ℕ) : Measurable (absLogIncrement p n) :=
  ((measurable_logOdds.comp (p.measurable_planner (n + 1))).sub
    (measurable_logOdds.comp (p.measurable_planner n))).abs

/-- Theorem 1 (arXiv:2602.08812v2, p. 11), local proof. -/
theorem theorem1_main {α : ℝ} (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m) (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
      ¬ EfficientLearning r ∨ AlmostSureMaximalOffers m p τ := by
  intro p τ r
  by_cases heff : EfficientLearning r
  swap; · exact Or.inl heff
  right
  obtain ⟨ε, hε, hl1⟩ := lemma_1 m α hcont hbayes hsymm htail
  have hpos := cdfPos_of hcont hbayes hsymm htail
  have hεne : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have hpre : ∑' n, preSignalMistakeProbability m p τ n ≠ ⊤ := by
    have h1 : ∑' n, ENNReal.ofReal ε * preSignalMistakeProbability m p τ n ≤
        ∑' n, mistakeProbability r n := ENNReal.tsum_le_tsum (fun n => hl1 p τ r n)
    rw [ENNReal.tsum_mul_left] at h1
    intro htop
    rw [htop, ENNReal.mul_top hεne] at h1
    exact (lt_of_le_of_lt h1 heff).ne rfl
  -- almost sure divergence of the planner log odds
  have hmin_sum : ∑' n, ∫⁻ ω, ENNReal.ofReal (min (p.plannerBelief n ω)
      (1 - p.plannerBelief n ω)) ∂priorLaw m ≠ ⊤ := by
    refine ne_top_of_le_ne_top hpre (ENNReal.tsum_le_tsum fun n => ?_)
    exact (min_planner_le n).trans (preSignal_ge_min hpos hcont r n)
  have hmeas_min : ∀ n, Measurable fun ω => ENNReal.ofReal (min (p.plannerBelief n ω)
      (1 - p.plannerBelief n ω)) := fun n =>
    ENNReal.measurable_ofReal.comp ((p.measurable_planner n).min
      (measurable_const.sub (p.measurable_planner n)))
  have hae_sum : ∀ᵐ ω ∂priorLaw m, ∑' n, ENNReal.ofReal (min (p.plannerBelief n ω)
      (1 - p.plannerBelief n ω)) ≠ ⊤ := by
    have hint : ∫⁻ ω, ∑' n, ENNReal.ofReal (min (p.plannerBelief n ω)
        (1 - p.plannerBelief n ω)) ∂priorLaw m ≠ ⊤ := by
      rw [lintegral_tsum fun n => (hmeas_min n).aemeasurable]
      exact hmin_sum
    exact (ae_lt_top' (Measurable.aemeasurable (Measurable.ennreal_tsum hmeas_min)) hint).mono
      fun ω h => h.ne
  have hdiv : ∀ᵐ ω ∂priorLaw m, ∀ K : ℝ, ∀ᶠ n in atTop,
      K < |logOdds (p.plannerBelief n ω)| := by
    filter_upwards [hae_sum] with ω hω
    intro K
    have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω
    have hpos' : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (1 + Real.exp K)) := by
      simp only [ENNReal.ofReal_pos]; positivity
    filter_upwards [(ht.eventually (gt_mem_nhds hpos'))] with n hn
    by_contra hle
    push_neg at hle
    obtain ⟨h0, h1⟩ := r.planner_interior n ω
    have := min_ge_of_logOdds h0 h1 hle
    exact absurd (ENNReal.ofReal_le_ofReal this) (not_le.2 hn)
  -- the bad events are null
  have hbad : ∀ k T : ℕ, priorLaw m {ω | ∀ n ≥ T,
      offeredMagnitude p τ n ω ≤ 1 - 1 / ((k : ℝ) + 1)} = 0 := by
    intro k T
    set barτ : ℝ := 1 - 1 / ((k : ℝ) + 1)
    have h0 : 0 ≤ barτ := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      simp only [barτ]; linarith
    have h1 : barτ < 1 := by simp only [barτ]; have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                             linarith
    obtain ⟨M, hM0, hM⟩ := lemma_2 m α hcont hbayes hsymm htail halpha barτ h0 h1
    set E := {ω | ∀ n ≥ T, offeredMagnitude p τ n ω ≤ barτ}
    have hEm : MeasurableSet E := by
      have : E = ⋂ n, {ω | T ≤ n → offeredMagnitude p τ n ω ≤ barτ} := by
        ext ω; simp [E]
      rw [this]
      refine MeasurableSet.iInter fun n => ?_
      by_cases hn : T ≤ n
      · simp only [hn, true_implies]
        exact measurableSet_le ((τ.measurable_offer n).comp (p.measurable_social n)).abs
          measurable_const
      · simp [hn]
    by_contra hne
    have hcover : E ⊆ ⋃ K : ℕ, E ∩ {ω | |logOdds (p.plannerBelief T ω)| ≤ K} := by
      intro ω hω
      obtain ⟨K, hK⟩ := exists_nat_ge (|logOdds (p.plannerBelief T ω)|)
      exact mem_iUnion.2 ⟨K, hω, hK⟩
    obtain ⟨K, hK⟩ : ∃ K : ℕ, priorLaw m (E ∩ {ω | |logOdds (p.plannerBelief T ω)| ≤ K}) ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne (measure_mono_null hcover (measure_iUnion_null hall))
    set E' := E ∩ {ω | |logOdds (p.plannerBelief T ω)| ≤ K}
    have hE'm : MeasurableSet E' := hEm.inter
      (measurableSet_le (measurable_logOdds.comp (p.measurable_planner T)).abs measurable_const)
    let f : ℕ → Ω → ℝ≥0∞ := fun t => E'.indicator
      (fun ω => ENNReal.ofReal |logOdds (p.plannerBelief t ω)|)
    have hf : ∀ t, Measurable (f t) := fun t =>
      (ENNReal.measurable_ofReal.comp (measurable_logOdds.comp
        (p.measurable_planner t)).abs).indicator hE'm
    let g : ℕ → Ω → ℝ≥0∞ := fun s ω => if |τ.offer s (p.socialBelief s ω)| ≤ barτ
      then ENNReal.ofReal (absLogIncrement p s ω) else 0
    have hg : ∀ s, Measurable (g s) := fun s =>
      Measurable.ite (measurableSet_le ((τ.measurable_offer s).comp
        (p.measurable_social s)).abs measurable_const)
        (ENNReal.measurable_ofReal.comp (measurable_absLogIncrement s)) measurable_const
    set B := ENNReal.ofReal K + ENNReal.ofReal M * ∑' n, preSignalMistakeProbability m p τ n
    have hB : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpre⟩
    have hbound : ∀ d : ℕ, ∫⁻ ω, f (T + d) ω ∂priorLaw m ≤ B := by
      intro d
      have hpt : ∀ ω, f (T + d) ω ≤ ENNReal.ofReal K + ∑ i ∈ Finset.range d, g (T + i) ω := by
        intro ω
        by_cases hω : ω ∈ E'
        · simp only [f, Set.indicator_of_mem hω]
          have hsum : ∑ i ∈ Finset.range d, g (T + i) ω =
              ∑ i ∈ Finset.range d, ENNReal.ofReal (absLogIncrement p (T + i) ω) := by
            apply Finset.sum_congr rfl; intro i _
            have : |τ.offer (T + i) (p.socialBelief (T + i) ω)| ≤ barτ := hω.1 (T + i) (by omega)
            simp only [g, this, if_true]
          rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (f := fun i => absLogIncrement p (T + i) ω)
              (fun i _ => abs_nonneg _),
            ← ENNReal.ofReal_add (p := (K : ℝ))
              (q := ∑ i ∈ Finset.range d, absLogIncrement p (T + i) ω) (Nat.cast_nonneg K)
              (Finset.sum_nonneg fun i _ => abs_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have := logOdds_telescope (p := p) T d ω
          have hK' : |logOdds (p.plannerBelief T ω)| ≤ K := hω.2
          linarith
        · simp only [f, Set.indicator_of_notMem hω]; exact zero_le
      calc ∫⁻ ω, f (T + d) ω ∂priorLaw m
          ≤ ∫⁻ ω, (ENNReal.ofReal K + ∑ i ∈ Finset.range d, g (T + i) ω) ∂priorLaw m :=
            lintegral_mono hpt
        _ = ENNReal.ofReal K + ∑ i ∈ Finset.range d, ∫⁻ ω, g (T + i) ω ∂priorLaw m := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_finset_sum _ (fun i _ => hg (T + i))]
        _ ≤ ENNReal.ofReal K + ∑ i ∈ Finset.range d,
              ENNReal.ofReal M * preSignalMistakeProbability m p τ (T + i) := by
            exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => hM p τ r (T + i))
        _ ≤ B := by
            rw [← Finset.mul_sum]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
            calc ∑ i ∈ Finset.range d, preSignalMistakeProbability m p τ (T + i)
                ≤ ∑' i, preSignalMistakeProbability m p τ (T + i) :=
                  ENNReal.sum_le_tsum _
              _ ≤ ∑' n, preSignalMistakeProbability m p τ n :=
                  ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective T) _
    have hfatou := lintegral_liminf_le (μ := priorLaw m) (u := atTop) hf
    have hlim_le : liminf (fun t => ∫⁻ ω, f t ω ∂priorLaw m) atTop ≤ B := by
      apply liminf_le_of_frequently_le'
      refine Eventually.frequently (eventually_atTop.2 ⟨T, fun t ht => ?_⟩)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hbound d
    have hae : ∀ᵐ ω ∂priorLaw m, E'.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ≤
        liminf (fun t => f t ω) atTop := by
      filter_upwards [hdiv] with ω hω
      by_cases h : ω ∈ E'
      · rw [Set.indicator_of_mem h]
        have habs : Tendsto (fun t => |logOdds (p.plannerBelief t ω)|) atTop atTop :=
          Filter.tendsto_atTop.2 fun K => (hω K).mono fun n hn => hn.le
        have ht : Tendsto (fun t => f t ω) atTop (𝓝 ⊤) := by
          simp only [f, Set.indicator_of_mem h]
          exact ENNReal.tendsto_ofReal_atTop.comp habs
        rw [ht.liminf_eq]
      · rw [Set.indicator_of_notMem h]; exact zero_le
    have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ ω, liminf (fun t => f t ω) atTop ∂priorLaw m := by
      calc (⊤ : ℝ≥0∞) = ∫⁻ ω, E'.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂priorLaw m := by
            rw [lintegral_indicator_const hE'm, ENNReal.top_mul hK]
        _ ≤ _ := lintegral_mono_ae hae
    exact hB (top_le_iff.1 (htop.trans (hfatou.trans hlim_le)))
  -- conclusion
  have hall : ∀ᵐ ω ∂priorLaw m, ∀ k T : ℕ, ¬ ∀ n ≥ T,
      offeredMagnitude p τ n ω ≤ 1 - 1 / ((k : ℝ) + 1) := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro T
    exact measure_eq_zero_iff_ae_notMem.1 (hbad k T)
  filter_upwards [hall] with ω hω
  constructor
  · intro ε' hε'
    refine ⟨0, fun n _ => ?_⟩
    obtain ⟨h0, h1⟩ := r.social_interior n ω
    have := τ.interior_lt_one n _ h0 h1
    unfold offeredMagnitude; linarith
  · intro ε' hε' N
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε'
    have := hω k N
    push_neg at this
    obtain ⟨n, hn, hlt⟩ := this
    exact ⟨n, hn, by linarith⟩

end SocialLearningInefficiency.Main.Infra

open SocialLearningInefficiency.Main

theorem solution {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
      ¬ EfficientLearning r ∨ AlmostSureMaximalOffers m p τ :=
  SocialLearningInefficiency.Main.Infra.theorem1_main hcont hbayes hsymm htail halpha
