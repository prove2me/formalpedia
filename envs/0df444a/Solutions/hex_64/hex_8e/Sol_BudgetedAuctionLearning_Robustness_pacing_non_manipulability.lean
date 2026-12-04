-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.pacing_non_manipulability
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:45:56.039782+00:00
-- url     : https://prove2.me/submissions/cfc6f1ce-f4f3-4672-8ebe-8f439f5afb4f

import Mathlib
import Definitions.hex_8f.hex_33.Def_BudgetedAuctionLearning_Robustness_DualPotential
import Theorems.hex_7b.hex_3d.Thm_BudgetedAuctionLearning_Robustness_dual_threshold_monotone
import Theorems.hex_ba.hex_d0.Thm_BudgetedAuctionLearning_Robustness_dual_threshold_at_zero
import Definitions.hex_30.hex_78.Def_BudgetedAuctionLearning_Robustness_RepeatedRun
import Theorems.hex_96.hex_ad.Thm_BudgetedAuctionLearning_Robustness_bse_strong_duality
import Theorems.hex_65.hex_bf.Thm_BudgetedAuctionLearning_Robustness_dual_threshold_eventually_zero
import Theorems.hex_d7.hex_40.Thm_BudgetedAuctionLearning_Robustness_smoothed_dual_properties
import Theorems.hex_0f.hex_6a.Thm_BudgetedAuctionLearning_Robustness_smoothed_potential_certificate
import Theorems.hex_7a.hex_15.Thm_BudgetedAuctionLearning_Robustness_bellman_potential_bound

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.C

/-! Basic measurability and bounds. -/

lemma meas_vL : Measurable (fun v : ValuePair => (v.1 : ℝ)) :=
  measurable_subtype_coe.comp measurable_fst

lemma meas_vO : Measurable (fun v : ValuePair => (v.2 : ℝ)) :=
  measurable_subtype_coe.comp measurable_snd

lemma meas_roundValue : Measurable (fun p : ℝ≥0 × ValuePair => roundValue p.1 p.2) := by
  unfold roundValue
  refine (meas_vO.comp measurable_snd).mul (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)

lemma meas_roundPayO (fmt : AuctionFormat) :
    Measurable (fun p : ℝ≥0 × ValuePair => roundPayO fmt p.1 p.2) := by
  unfold roundPayO auctionPayO
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)
  · cases fmt
    · exact measurable_coe_nnreal_real.comp measurable_fst
    · exact meas_vL.comp measurable_snd

lemma meas_roundPayL (fmt : AuctionFormat) :
    Measurable (fun p : ℝ≥0 × ValuePair => roundPayL fmt p.1 p.2) := by
  unfold roundPayL auctionPayL
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)
  · cases fmt
    · exact meas_vL.comp measurable_snd
    · exact measurable_coe_nnreal_real.comp measurable_fst

lemma meas_fv (a : FakeValue) : Measurable (fun v : ValuePair => (a.toFun v.2, v)) :=
  (a.measurable_toFun.comp measurable_snd).prodMk measurable_id

lemma roundValue_nonneg (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundValue b v := by
  unfold roundValue
  exact mul_nonneg v.2.2.1 (by split_ifs <;> norm_num)

lemma roundValue_le (b : ℝ≥0) (v : ValuePair) : roundValue b v ≤ (v.2 : ℝ) := by
  unfold roundValue
  have h0 := v.2.2.1
  split_ifs <;> simp [h0]

lemma roundValue_le_one (b : ℝ≥0) (v : ValuePair) : roundValue b v ≤ 1 :=
  (roundValue_le b v).trans v.2.2.2

lemma roundPayO_nonneg (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundPayO fmt b v := by
  unfold roundPayO auctionPayO
  split_ifs
  · cases fmt
    · exact b.2
    · exact v.1.2.1
  · exact le_rfl

lemma roundPayO_le (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) {M : ℝ} (hM : 1 ≤ M)
    (hb : (b : ℝ) ≤ M) : roundPayO fmt b v ≤ M := by
  unfold roundPayO auctionPayO
  split_ifs
  · cases fmt
    · exact hb
    · exact v.1.2.2.trans hM
  · linarith

lemma roundPayL_nonneg (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundPayL fmt b v := by
  unfold roundPayL auctionPayL
  split_ifs
  · exact le_rfl
  · cases fmt
    · exact v.1.2.1
    · exact b.2

lemma roundPayL_le_one (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : roundPayL fmt b v ≤ 1 := by
  unfold roundPayL auctionPayL
  split_ifs with h
  · exact zero_le_one
  · cases fmt
    · exact v.1.2.2
    · exact (not_lt.mp h).trans v.1.2.2

/-! Real-valued expectations. -/

noncomputable def U (D : Measure ValuePair) (a : FakeValue) : ℝ := ∫ v, roundValue (a.toFun v.2) v ∂D
noncomputable def Q (fmt : AuctionFormat) (D : Measure ValuePair) (a : FakeValue) : ℝ :=
  ∫ v, roundPayO fmt (a.toFun v.2) v ∂D
noncomputable def P (fmt : AuctionFormat) (D : Measure ValuePair) (a : FakeValue) : ℝ :=
  ∫ v, roundPayL fmt (a.toFun v.2) v ∂D

def Bdd (M : ℝ) (a : FakeValue) : Prop := ∀ x, ((a.toFun x : ℝ≥0) : ℝ) ≤ M

variable (D : Measure ValuePair) [IsProbabilityMeasure D]

lemma int_bdd {f : ValuePair → ℝ} (hf : Measurable f) {M : ℝ} (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ M) :
    Integrable f D :=
  Integrable.of_bound (C := M) hf.aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]; exact h1 v)

lemma int_U (a : FakeValue) : Integrable (fun v => roundValue (a.toFun v.2) v) D :=
  int_bdd D (meas_roundValue.comp (meas_fv a)) (fun v => roundValue_nonneg _ _)
    (fun v => roundValue_le_one _ _)

lemma int_Q (fmt : AuctionFormat) {a : FakeValue} {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) :
    Integrable (fun v => roundPayO fmt (a.toFun v.2) v) D :=
  int_bdd D ((meas_roundPayO fmt).comp (meas_fv a)) (fun v => roundPayO_nonneg _ _ _)
    (fun v => roundPayO_le _ _ _ hM (ha _))

lemma int_P (fmt : AuctionFormat) (a : FakeValue) :
    Integrable (fun v => roundPayL fmt (a.toFun v.2) v) D :=
  int_bdd D ((meas_roundPayL fmt).comp (meas_fv a)) (fun v => roundPayL_nonneg _ _ _)
    (fun v => roundPayL_le_one _ _ _)

lemma int_vO : Integrable (fun v : ValuePair => (v.2 : ℝ)) D :=
  int_bdd D meas_vO (fun v => v.2.2.1) (fun v => v.2.2.2)

lemma int_vL : Integrable (fun v : ValuePair => (v.1 : ℝ)) D :=
  int_bdd D meas_vL (fun v => v.1.2.1) (fun v => v.1.2.2)

lemma expValue_eq (a : FakeValue) : expValue D a = ENNReal.ofReal (U D a) := by
  unfold expValue U
  rw [ofReal_integral_eq_lintegral_ofReal (int_U D a)
    (Eventually.of_forall fun v => roundValue_nonneg _ _)]

lemma expPayO_eq (fmt : AuctionFormat) {a : FakeValue} {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) :
    expPayO fmt D a = ENNReal.ofReal (Q fmt D a) := by
  unfold expPayO Q
  rw [ofReal_integral_eq_lintegral_ofReal (int_Q D fmt hM ha)
    (Eventually.of_forall fun v => roundPayO_nonneg _ _ _)]

lemma expPayL_eq (fmt : AuctionFormat) (a : FakeValue) : expPayL fmt D a = ENNReal.ofReal (P fmt D a) := by
  unfold expPayL P
  rw [ofReal_integral_eq_lintegral_ofReal (int_P D fmt a)
    (Eventually.of_forall fun v => roundPayL_nonneg _ _ _)]

omit [IsProbabilityMeasure D] in
lemma U_nonneg (a : FakeValue) : 0 ≤ U D a := integral_nonneg fun _ => roundValue_nonneg _ _
omit [IsProbabilityMeasure D] in
lemma Q_nonneg (fmt : AuctionFormat) (a : FakeValue) : 0 ≤ Q fmt D a :=
  integral_nonneg fun _ => roundPayO_nonneg _ _ _
omit [IsProbabilityMeasure D] in
lemma P_nonneg (fmt : AuctionFormat) (a : FakeValue) : 0 ≤ P fmt D a :=
  integral_nonneg fun _ => roundPayL_nonneg _ _ _

omit [IsProbabilityMeasure D] in
lemma meanO_nonneg : 0 ≤ meanOptimizerValue D := integral_nonneg fun v => v.2.2.1

lemma expPayL_toReal (fmt : AuctionFormat) (a : FakeValue) : (expPayL fmt D a).toReal = P fmt D a := by
  rw [expPayL_eq, ENNReal.toReal_ofReal (P_nonneg D fmt a)]

/-! Truncation of fake values. -/

noncomputable def trunc (M : ℝ≥0) (a : FakeValue) : FakeValue :=
  ⟨fun x => min (a.toFun x) M, a.measurable_toFun.min measurable_const⟩

lemma bdd_trunc (M : ℝ≥0) (a : FakeValue) : Bdd M (trunc M a) := fun x => by
  show ((min (a.toFun x) M : ℝ≥0) : ℝ) ≤ M
  exact_mod_cast min_le_right _ _

lemma vL_lt_min {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    ((v.1 : ℝ) < ((min b M : ℝ≥0) : ℝ)) ↔ (v.1 : ℝ) < (b : ℝ) := by
  rw [NNReal.coe_min, lt_min_iff]
  exact and_iff_left (v.1.2.2.trans_lt hM)

lemma roundValue_min {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundValue (min b M) v = roundValue b v := by
  unfold roundValue
  simp only [vL_lt_min hM]

lemma roundPayL_min (fmt : AuctionFormat) {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundPayL fmt (min b M) v = roundPayL fmt b v := by
  unfold roundPayL auctionPayL
  by_cases h : (v.1 : ℝ) < (b : ℝ)
  · rw [if_pos h, if_pos ((vL_lt_min hM v).2 h)]
  · rw [if_neg h, if_neg (mt (vL_lt_min hM v).1 h)]
    have : min b M = b := by
      refine min_eq_left ?_
      have : (b : ℝ) ≤ M := (not_lt.mp h).trans (v.1.2.2.trans hM.le)
      exact_mod_cast this
    rw [this]

lemma roundPayO_min_le (fmt : AuctionFormat) {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundPayO fmt (min b M) v ≤ roundPayO fmt b v := by
  unfold roundPayO auctionPayO
  by_cases h : (v.1 : ℝ) < (b : ℝ)
  · rw [if_pos h, if_pos ((vL_lt_min hM v).2 h)]
    cases fmt
    · exact_mod_cast min_le_left b M
    · exact le_rfl
  · rw [if_neg h, if_neg (mt (vL_lt_min hM v).1 h)]

lemma expValue_trunc {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expValue D (trunc M a) = expValue D a := by
  unfold expValue
  refine lintegral_congr fun v => ?_
  exact congrArg _ (roundValue_min hM v)

lemma expPayL_trunc (fmt : AuctionFormat) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expPayL fmt D (trunc M a) = expPayL fmt D a := by
  unfold expPayL
  refine lintegral_congr fun v => ?_
  exact congrArg _ (roundPayL_min fmt hM v)

omit [IsProbabilityMeasure D] in
lemma expPayO_trunc_le (fmt : AuctionFormat) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expPayO fmt D (trunc M a) ≤ expPayO fmt D a := by
  unfold expPayO
  refine lintegral_mono fun v => ?_
  exact ENNReal.ofReal_le_ofReal (roundPayO_min_le fmt hM v)

/-! The dual function. -/

noncomputable def obj (fmt : AuctionFormat) (D : Measure ValuePair) (ρL μ lam g : ℝ) (a : FakeValue) : ℝ :=
  U D a - μ * lam * Q fmt D a + g * (ρL - lam * P fmt D a)

noncomputable def term (fmt : AuctionFormat) (D : Measure ValuePair) (ρL μ lam g : ℝ) (a : FakeValue) : EReal :=
  (((expValue D a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * expPayO fmt D a : ℝ≥0∞) : EReal)) +
      ((g * (ρL - lam * (expPayL fmt D a).toReal) : ℝ) : EReal)

omit [IsProbabilityMeasure D] in
lemma dual_def (fmt : AuctionFormat) (ρL μ lam g : ℝ) :
    dualFunction fmt D ρL μ lam g = ⨆ a, term fmt D ρL μ lam g a := rfl

lemma term_eq (fmt : AuctionFormat) (ρL μ lam g : ℝ) (hμl : 0 ≤ μ * lam) {a : FakeValue} {M : ℝ}
    (hM : 1 ≤ M) (ha : Bdd M a) :
    term fmt D ρL μ lam g a = ((obj fmt D ρL μ lam g a : ℝ) : EReal) := by
  unfold term obj
  rw [expValue_eq, expPayO_eq D fmt hM ha, expPayL_toReal, ← ENNReal.ofReal_mul hμl,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left (U_nonneg D a),
    max_eq_left (mul_nonneg hμl (Q_nonneg D fmt a)), ← EReal.coe_sub, ← EReal.coe_add]

lemma term_le_trunc (fmt : AuctionFormat) (ρL μ lam g : ℝ) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    term fmt D ρL μ lam g a ≤ term fmt D ρL μ lam g (trunc M a) := by
  unfold term
  rw [expValue_trunc D hM, expPayL_trunc D fmt hM]
  refine add_le_add (EReal.sub_le_sub le_rfl ?_) le_rfl
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2
    (mul_le_mul le_rfl (expPayO_trunc_le D fmt hM a) zero_le zero_le)

lemma dual_le (fmt : AuctionFormat) (ρL μ lam g : ℝ) (hμl : 0 ≤ μ * lam) {M : ℝ} (hM : 1 < M)
    (c : EReal) :
    dualFunction fmt D ρL μ lam g ≤ c ↔
      ∀ a, Bdd M a → ((obj fmt D ρL μ lam g a : ℝ) : EReal) ≤ c := by
  rw [dual_def]
  constructor
  · intro h a ha
    rw [← term_eq D fmt ρL μ lam g hμl hM.le ha]
    exact (le_iSup (term fmt D ρL μ lam g) a).trans h
  · intro h
    refine iSup_le fun a => ?_
    have hM' : (1 : ℝ) < (M.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal M (by linarith)]; exact hM
    have hb : Bdd M (trunc M.toNNReal a) := by
      have := bdd_trunc M.toNNReal a
      rwa [Real.coe_toNNReal M (by linarith)] at this
    refine (term_le_trunc D fmt ρL μ lam g hM' a).trans ?_
    rw [term_eq D fmt ρL μ lam g hμl hM.le hb]
    exact h _ hb

/-! Randomized fake values. -/

lemma meas_ofReal_value (v : ValuePair) : Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundValue b v)) :=
  (meas_roundValue.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
lemma meas_ofReal_payO (fmt : AuctionFormat) (v : ValuePair) :
    Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundPayO fmt b v)) :=
  ((meas_roundPayO fmt).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
lemma meas_ofReal_payL (fmt : AuctionFormat) (v : ValuePair) :
    Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundPayL fmt b v)) :=
  ((meas_roundPayL fmt).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

noncomputable def mixK (t : ℝ) (a b : FakeValue) : Kernel I ℝ≥0 where
  toFun x := ENNReal.ofReal t • Measure.dirac (a.toFun x) + ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp a.measurable_toFun)).const_mul _).add
      (((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp b.measurable_toFun)).const_mul _)

noncomputable def mixV (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : FakeValue) : RandomizedFakeValue :=
  ⟨mixK t a b, ⟨fun x => ⟨by
    show (ENNReal.ofReal t • Measure.dirac (a.toFun x) +
      ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun x)) Set.univ = 1
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    simp⟩⟩⟩

lemma lint_mix (t : ℝ) (a b : FakeValue) (f : ℝ≥0 → ValuePair → ℝ≥0∞)
    (hf : ∀ v, Measurable (fun c => f c v))
    (ha : Measurable (fun v : ValuePair => f (a.toFun v.2) v)) :
    ∫⁻ v, ∫⁻ c, f c v ∂(mixK t a b v.2) ∂D =
      ENNReal.ofReal t * (∫⁻ v, f (a.toFun v.2) v ∂D) +
        ENNReal.ofReal (1 - t) * (∫⁻ v, f (b.toFun v.2) v ∂D) := by
  have h : ∀ v : ValuePair, ∫⁻ c, f c v ∂(mixK t a b v.2) =
      ENNReal.ofReal t * f (a.toFun v.2) v + ENNReal.ofReal (1 - t) * f (b.toFun v.2) v := by
    intro v
    show ∫⁻ c, f c v ∂(ENNReal.ofReal t • Measure.dirac (a.toFun v.2) +
      ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun v.2)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hf v), lintegral_dirac' _ (hf v)]
    rfl
  simp only [h]
  rw [lintegral_add_left (ha.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma rand_mix (fmt : AuctionFormat) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : FakeValue) {M : ℝ}
    (hM : 1 ≤ M) (ha : Bdd M a) (hb : Bdd M b) :
    randValue D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * U D a + (1 - t) * U D b) ∧
    randPayO fmt D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * Q fmt D a + (1 - t) * Q fmt D b) ∧
    randPayL fmt D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * P fmt D a + (1 - t) * P fmt D b) := by
  have ht' : 0 ≤ 1 - t := by linarith
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal t * ENNReal.ofReal x + ENNReal.ofReal (1 - t) * ENNReal.ofReal y =
        ENNReal.ofReal (t * x + (1 - t) * y) := by
    intro x y hx hy
    rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul ht',
      ← ENNReal.ofReal_add (mul_nonneg ht0 hx) (mul_nonneg ht' hy)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← key _ _ (U_nonneg D a) (U_nonneg D b), ← expValue_eq, ← expValue_eq]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundValue c v)) meas_ofReal_value
      (meas_roundValue.comp (meas_fv a)).ennreal_ofReal
  · rw [← key _ _ (Q_nonneg D fmt a) (Q_nonneg D fmt b), ← expPayO_eq D fmt hM ha,
      ← expPayO_eq D fmt hM hb]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundPayO fmt c v)) (meas_ofReal_payO fmt)
      ((meas_roundPayO fmt).comp (meas_fv a)).ennreal_ofReal
  · rw [← key _ _ (P_nonneg D fmt a) (P_nonneg D fmt b), ← expPayL_eq, ← expPayL_eq]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundPayL fmt c v)) (meas_ofReal_payL fmt)
      ((meas_roundPayL fmt).comp (meas_fv a)).ennreal_ofReal

/-! The Lagrangian benchmark. -/

lemma lint_vO : ∫⁻ v, ENNReal.ofReal (v.2 : ℝ) ∂D = ENNReal.ofReal (meanOptimizerValue D) := by
  unfold meanOptimizerValue
  rw [ofReal_integral_eq_lintegral_ofReal (int_vO D) (Eventually.of_forall fun v => v.2.2.1)]

lemma randValue_le (V : RandomizedFakeValue) : randValue D V ≤ ENNReal.ofReal (meanOptimizerValue D) := by
  rw [← lint_vO]
  refine lintegral_mono fun v => ?_
  have := V.isMarkov
  calc ∫⁻ b, ENNReal.ofReal (roundValue b v) ∂(V.kernel v.2)
      ≤ ∫⁻ _, ENNReal.ofReal (v.2 : ℝ) ∂(V.kernel v.2) :=
        lintegral_mono fun b => ENNReal.ofReal_le_ofReal (roundValue_le _ _)
    _ = ENNReal.ofReal (v.2 : ℝ) := by simp

lemma bench_le (fmt : AuctionFormat) (ρL μ : ℝ) :
    lagrangianBenchmark fmt D ρL μ ≤ ((meanOptimizerValue D : ℝ) : EReal) := by
  unfold lagrangianBenchmark
  refine iSup_le fun V => iSup_le fun lam => iSup_le fun _ => ?_
  calc ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
      ≤ ((randValue D V : ℝ≥0∞) : EReal) - 0 :=
        EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)
    _ = ((randValue D V : ℝ≥0∞) : EReal) := sub_zero _
    _ ≤ ((ENNReal.ofReal (meanOptimizerValue D) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (randValue_le D V)
    _ = ((meanOptimizerValue D : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (meanO_nonneg D)]

omit [IsProbabilityMeasure D] in
lemma le_bench (fmt : AuctionFormat) (ρL μ : ℝ) (V : RandomizedFakeValue) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ENNReal.ofReal ρL ≤ ENNReal.ofReal lam * randPayL fmt D V) :
    ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
      ≤ lagrangianBenchmark fmt D ρL μ :=
  le_iSup_of_le V (le_iSup_of_le lam (le_iSup_of_le (show _ ∧ _ from ⟨hl, h⟩) le_rfl))

/-- Two-point mixtures of bounded fake values are admissible in program (5). -/
lemma le_bench_mix (fmt : AuctionFormat) (ρL μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a b : FakeValue) {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) (hb : Bdd M b) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ρL ≤ lam * (t * P fmt D a + (1 - t) * P fmt D b)) :
    ((t * (U D a - μ * lam * Q fmt D a) + (1 - t) * (U D b - μ * lam * Q fmt D b) : ℝ) : EReal)
      ≤ lagrangianBenchmark fmt D ρL μ := by
  have ht' : 0 ≤ 1 - t := by linarith
  obtain ⟨h1, h2, h3⟩ := rand_mix D fmt t ht0 ht1 a b hM ha hb
  have := le_bench D fmt ρL μ (mixV t ht0 ht1 a b) lam hl (by
    rw [h3, ← ENNReal.ofReal_mul hl]; exact ENNReal.ofReal_le_ofReal h)
  have hQ : 0 ≤ t * Q fmt D a + (1 - t) * Q fmt D b :=
    add_nonneg (mul_nonneg ht0 (Q_nonneg D fmt a)) (mul_nonneg ht' (Q_nonneg D fmt b))
  have hU : 0 ≤ t * U D a + (1 - t) * U D b :=
    add_nonneg (mul_nonneg ht0 (U_nonneg D a)) (mul_nonneg ht' (U_nonneg D b))
  rw [h1, h2, ← ENNReal.ofReal_mul (mul_nonneg hμ hl), EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left hU,
    max_eq_left (mul_nonneg (mul_nonneg hμ hl) hQ), ← EReal.coe_sub] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma le_bench_det (fmt : AuctionFormat) (ρL μ : ℝ) (hμ : 0 ≤ μ)
    (a : FakeValue) {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ρL ≤ lam * P fmt D a) :
    ((U D a - μ * lam * Q fmt D a : ℝ) : EReal) ≤ lagrangianBenchmark fmt D ρL μ := by
  have := le_bench_mix D fmt ρL μ hμ 1 zero_le_one le_rfl a a hM ha ha lam hl (by simpa using h)
  simpa using this

/-! A one-constraint Lagrange duality lemma for two-point mixtures. -/

/-! The small constant bid. -/

noncomputable def cst (b : ℝ≥0) : FakeValue := ⟨fun _ => b, measurable_const⟩

lemma bdd_cst (b : ℝ≥0) (M : ℝ) (h : (b : ℝ) ≤ M) : Bdd M (cst b) := fun _ => h

noncomputable def mass (δ : ℝ) : ℝ := D.real {v : ValuePair | δ ≤ (v.1 : ℝ)}

lemma ms_ge (δ : ℝ) : MeasurableSet {v : ValuePair | δ ≤ (v.1 : ℝ)} :=
  measurableSet_le measurable_const meas_vL

lemma exists_mass (hEL : 0 < meanLearnerValue D) : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ 0 < mass D δ0 := by
  by_contra hc
  push Not at hc
  have hz : ∀ n : ℕ, D {v : ValuePair | (1 : ℝ) / (n + 1) ≤ (v.1 : ℝ)} = 0 := by
    intro n
    have := hc (1 / (n + 1)) (by positivity) (by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have h0 : mass D (1 / (n + 1)) = 0 := le_antisymm this measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0
  have hpos : D {v : ValuePair | 0 < (v.1 : ℝ)} = 0 := by
    have : {v : ValuePair | 0 < (v.1 : ℝ)} ⊆ ⋃ n : ℕ, {v : ValuePair | (1 : ℝ) / (n + 1) ≤ (v.1 : ℝ)} := by
      intro v hv
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hv
      exact Set.mem_iUnion.2 ⟨n, hn.le⟩
    exact measure_mono_null this (measure_iUnion_null hz)
  have : (fun v : ValuePair => (v.1 : ℝ)) =ᵐ[D] 0 := by
    refine measure_mono_null (fun v hv => ?_) hpos
    exact lt_of_le_of_ne v.1.2.1 (Ne.symm hv)
  have h0 : meanLearnerValue D = 0 := by
    unfold meanLearnerValue
    rw [integral_congr_ae this]; simp
  linarith

lemma mass_anti {δ δ' : ℝ} (h : δ ≤ δ') : mass D δ' ≤ mass D δ :=
  measureReal_mono fun _ hv => le_trans h hv

lemma P_cst_ge (fmt : AuctionFormat) (δ : ℝ≥0) :
    ∫ v in {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)},
        (match fmt with | .firstPrice => (v.1 : ℝ) | .secondPrice => (δ : ℝ)) ∂D ≤ P fmt D (cst δ) := by
  rw [← integral_indicator (ms_ge _)]
  refine integral_mono (Integrable.indicator ?_ (ms_ge _)) (int_P D fmt _) (fun v => ?_)
  · cases fmt
    · exact int_vL D
    · exact integrable_const _
  · by_cases h : (δ : ℝ) ≤ (v.1 : ℝ)
    · rw [Set.indicator_of_mem (show v ∈ {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)} from h)]
      have h' : ¬ (v.1 : ℝ) < (δ : ℝ) := not_lt.mpr h
      cases fmt <;> simp [roundPayL, auctionPayL, cst, h']
    · rw [Set.indicator_of_notMem (show v ∉ {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)} from h)]
      exact roundPayL_nonneg _ _ _

lemma setInt_const (δ c : ℝ) :
    ∫ _ in {v : ValuePair | δ ≤ (v.1 : ℝ)}, c ∂D = mass D δ * c := by
  rw [setIntegral_const, smul_eq_mul]; rfl

lemma P_cst_ge_mass (fmt : AuctionFormat) (δ : ℝ≥0) : (δ : ℝ) * mass D δ ≤ P fmt D (cst δ) := by
  refine le_trans ?_ (P_cst_ge D fmt δ)
  rw [mul_comm, ← setInt_const]
  refine setIntegral_mono_on (integrable_const _).integrableOn ?_ (ms_ge _) (fun v hv => ?_)
  · cases fmt
    · exact (int_vL D).integrableOn
    · exact (integrable_const _).integrableOn
  · cases fmt
    · exact hv
    · exact le_rfl

lemma tendsto_mid : Tendsto (fun n : ℕ => D.real {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)})
    atTop (𝓝 0) := by
  let s : ℕ → Set ValuePair := fun n => {v | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)}
  have hs : ∀ n, MeasurableSet (s n) := fun n =>
    (measurableSet_lt measurable_const meas_vL).inter (measurableSet_lt meas_vL measurable_const)
  have hanti : Antitone s := by
    intro m n hmn v hv
    refine ⟨hv.1, hv.2.trans_le ?_⟩
    exact Nat.one_div_le_one_div hmn
  have hempty : (⋂ n, s n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv => ?_
    have h0 := (Set.mem_iInter.1 hv 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) h0
    exact lt_asymm hn (Set.mem_iInter.1 hv n).2
  have := tendsto_measure_iInter_atTop (μ := D) (fun n => (hs n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at this
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this

/-- A small constant bid costs the optimizer almost nothing at the learner's matching multiplier. -/
lemma small_bid (fmt : AuctionFormat) (ρL : ℝ) (hρL : 0 < ρL) (hEL : 0 < meanLearnerValue D)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ≥0, (0 : ℝ) < δ ∧ (δ : ℝ) ≤ 1 ∧ 0 < P fmt D (cst δ) ∧
      ρL / P fmt D (cst δ) * Q fmt D (cst δ) < τ := by
  obtain ⟨δ0, hδ0, hδ01, hm⟩ := exists_mass D hEL
  have key : ∀ δ : ℝ≥0, (0 : ℝ) < δ → (δ : ℝ) ≤ δ0 → 0 < P fmt D (cst δ) := by
    intro δ hδ hle
    exact lt_of_lt_of_le (mul_pos hδ (lt_of_lt_of_le hm (mass_anti D hle))) (P_cst_ge_mass D fmt δ)
  cases fmt
  · -- first price
    set κ := ∫ v in {v : ValuePair | δ0 ≤ (v.1 : ℝ)}, (v.1 : ℝ) ∂D with hκ
    have hκpos : 0 < κ := by
      have h1 : mass D δ0 * δ0 ≤ κ := by
        rw [← setInt_const]
        exact setIntegral_mono_on (integrable_const _).integrableOn (int_vL D).integrableOn (ms_ge _)
          (fun v hv => hv)
      exact lt_of_lt_of_le (mul_pos hm hδ0) h1
    set d : ℝ := min δ0 (τ * κ / (2 * ρL)) with hd
    have hdpos : 0 < d := lt_min hδ0 (by positivity)
    have hdc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hdpos.le
    refine ⟨d.toNNReal, by rw [hdc]; exact hdpos, by rw [hdc]; exact (min_le_left _ _).trans hδ01,
      key _ (by rw [hdc]; exact hdpos) (by rw [hdc]; exact min_le_left _ _), ?_⟩
    have hP : κ ≤ P .firstPrice D (cst d.toNNReal) := by
      refine le_trans ?_ (P_cst_ge D .firstPrice d.toNNReal)
      simp only [hdc]
      refine setIntegral_mono_set (int_vL D).integrableOn
        (Eventually.of_forall fun v => v.1.2.1) (Eventually.of_forall fun v hv => ?_)
      exact le_trans (min_le_left _ _) (show δ0 ≤ (v.1 : ℝ) from hv)
    have hQ : Q .firstPrice D (cst d.toNNReal) ≤ d := by
      have hb : Bdd 1 (cst d.toNNReal) := bdd_cst _ _ (by rw [hdc]; exact (min_le_left _ _).trans hδ01)
      have := integral_mono (int_Q D .firstPrice le_rfl hb) (integrable_const d) (fun v => by
        show roundPayO .firstPrice d.toNNReal v ≤ d
        unfold roundPayO auctionPayO
        split_ifs
        · exact hdc.le
        · exact hdpos.le)
      simpa [Q] using this
    have hPpos : 0 < P .firstPrice D (cst d.toNNReal) := lt_of_lt_of_le hκpos hP
    rw [div_mul_eq_mul_div, div_lt_iff₀ hPpos]
    have h1 : ρL * Q .firstPrice D (cst d.toNNReal) ≤ τ * κ / 2 := by
      have h2 : d ≤ τ * κ / (2 * ρL) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      have := mul_le_mul_of_nonneg_left hQ hρL.le
      nlinarith
    have : τ * κ ≤ τ * P .firstPrice D (cst d.toNNReal) := mul_le_mul_of_nonneg_left hP hτ.le
    have : 0 < τ * κ := mul_pos hτ hκpos
    linarith
  · -- second price
    have hlim := tendsto_mid D
    have hev : ∀ᶠ n : ℕ in atTop,
        D.real {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)} < τ * mass D δ0 / (2 * ρL) :=
      hlim.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < δ0 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ0)
    obtain ⟨n, hn, hn2⟩ := (hev.and hev2).exists
    set d : ℝ := 1 / (n + 1) with hd
    have hdpos : 0 < d := by positivity
    have hdc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hdpos.le
    have hPpos : 0 < P .secondPrice D (cst d.toNNReal) :=
      key _ (by rw [hdc]; exact hdpos) (by rw [hdc]; exact hn2.le)
    refine ⟨d.toNNReal, by rw [hdc]; exact hdpos, by rw [hdc]; exact hn2.le.trans hδ01, hPpos, ?_⟩
    have hP : d * mass D δ0 ≤ P .secondPrice D (cst d.toNNReal) := by
      refine le_trans ?_ (P_cst_ge_mass D .secondPrice d.toNNReal)
      rw [hdc]
      exact mul_le_mul_of_nonneg_left (mass_anti D hn2.le) hdpos.le
    set s := {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < d} with hs
    have hsm : MeasurableSet s :=
      (measurableSet_lt measurable_const meas_vL).inter (measurableSet_lt meas_vL measurable_const)
    have hQ : Q .secondPrice D (cst d.toNNReal) ≤ d * D.real s := by
      have hb : Bdd 1 (cst d.toNNReal) := bdd_cst _ _ (by rw [hdc]; exact hn2.le.trans hδ01)
      have := integral_mono (int_Q D .secondPrice le_rfl hb)
        ((integrable_const d).indicator hsm) (fun v => by
        show roundPayO .secondPrice d.toNNReal v ≤ s.indicator (fun _ => d) v
        unfold roundPayO auctionPayO
        rw [hdc]
        split_ifs with h
        · rcases v.1.2.1.lt_or_eq with h0 | h0
          · rw [Set.indicator_of_mem (show v ∈ s from ⟨h0, h⟩)]; exact h.le
          · simp only
            rw [← h0]
            exact Set.indicator_nonneg (fun _ _ => hdpos.le) _
        · exact Set.indicator_nonneg (fun _ _ => hdpos.le) _)
      rw [integral_indicator hsm, setIntegral_const, smul_eq_mul, mul_comm] at this
      exact this
    rw [div_mul_eq_mul_div, div_lt_iff₀ hPpos]
    have h1 : ρL * D.real s < τ * mass D δ0 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hn
      nlinarith
    have h2 : ρL * Q .secondPrice D (cst d.toNNReal) ≤ d * (ρL * D.real s) := by
      have := mul_le_mul_of_nonneg_left hQ hρL.le
      nlinarith
    have h3 : d * (ρL * D.real s) < d * (τ * mass D δ0 / 2) := mul_lt_mul_of_pos_left h1 hdpos
    have h4 : τ * (d * mass D δ0) ≤ τ * P .secondPrice D (cst d.toNNReal) :=
      mul_le_mul_of_nonneg_left hP hτ.le
    have h5 : 0 < τ * (d * mass D δ0) := mul_pos hτ (mul_pos hdpos hm)
    nlinarith

/-- With `E[v_L] > 0` the benchmark is a real number. -/
lemma bench_real (fmt : AuctionFormat) (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ)
    (hEL : 0 < meanLearnerValue D) : ∃ r : ℝ, lagrangianBenchmark fmt D ρL μ = (r : EReal) := by
  obtain ⟨δ, hδ, hδ1, hP, -⟩ := small_bid D fmt ρL hρL hEL 1 one_pos
  have h := le_bench_det D fmt ρL μ hμ (cst δ) (M := 1) le_rfl (bdd_cst _ _ hδ1)
    (ρL / P fmt D (cst δ)) (div_nonneg hρL.le hP.le) (by rw [div_mul_cancel₀ _ hP.ne'])
  have h' := bench_le D fmt ρL μ
  refine ⟨(lagrangianBenchmark fmt D ρL μ).toReal, (EReal.coe_toReal ?_ ?_).symm⟩
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h'
  · intro hb
    rw [hb] at h
    exact absurd h (not_le.mpr (EReal.bot_lt_coe _))

end Dev.C
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Thr
open Dev.C

variable (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]

noncomputable def gs (ρL μ lam : ℝ) : ℝ := (dualThreshold fmt D ρL μ lam).toReal

/-- `g★` is a real number in `[g★(0), 0]`, and the supremum defining it is attained. -/
lemma facts (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) (r : ℝ)
    (hr : lagrangianBenchmark fmt D ρL μ = (r : EReal)) (lam : ℝ) (hl : 0 ≤ lam) :
    dualThreshold fmt D ρL μ lam = ((gs fmt D ρL μ lam : ℝ) : EReal) ∧
    gs fmt D ρL μ 0 ≤ gs fmt D ρL μ lam ∧ gs fmt D ρL μ lam ≤ 0 ∧
    ∀ M : ℝ, 1 < M → ∀ a, Bdd M a → obj fmt D ρL μ lam (gs fmt D ρL μ lam) a ≤ r := by
  have hm : 0 ≤ μ * lam := mul_nonneg hμ hl
  have hle0 : ∀ x : ℝ, dualThreshold fmt D ρL μ x ≤ 0 := by
    intro x
    unfold dualThreshold
    exact iSup_le fun g => iSup_le fun hg => by exact_mod_cast hg.1
  have h0 : ⊥ < dualThreshold fmt D ρL μ 0 := by
    rw [(dual_threshold_at_zero fmt D ρL μ hρL hμ).1, hr, ← EReal.coe_sub, ← EReal.coe_neg,
      ← EReal.coe_div]
    exact EReal.bot_lt_coe _
  have hmono := dual_threshold_monotone fmt D ρL μ hρL hμ (Set.self_mem_Ici) (show lam ∈ Set.Ici (0:ℝ) from hl) hl
  have hne_bot : ∀ x : ℝ, dualThreshold fmt D ρL μ 0 ≤ dualThreshold fmt D ρL μ x →
      dualThreshold fmt D ρL μ x = ((gs fmt D ρL μ x : ℝ) : EReal) := by
    intro x hx
    refine (EReal.coe_toReal ?_ ?_).symm
    · exact ne_top_of_le_ne_top EReal.zero_ne_top (hle0 x)
    · exact (h0.trans_le hx).ne'
  have e0 := hne_bot 0 le_rfl
  have el := hne_bot lam hmono
  refine ⟨el, ?_, ?_, ?_⟩
  · rw [e0, el] at hmono
    exact_mod_cast hmono
  · have := hle0 lam
    rw [el] at this
    exact_mod_cast this
  intro M hM a ha
  set S : Set ℝ := {g | g ≤ 0 ∧ dualFunction fmt D ρL μ lam g ≤ (r : EReal)} with hS
  have hdt : dualThreshold fmt D ρL μ lam = ⨆ (g : ℝ) (_ : g ∈ S), (g : EReal) := by
    unfold dualThreshold; rw [hr]; rfl
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exfalso
      have : dualThreshold fmt D ρL μ lam = ⊥ := by
        rw [hdt, he]; simp
      rw [el] at this
      exact EReal.coe_ne_bot _ this
    · exact hne
  have hbdd : BddAbove S := ⟨0, fun g hg => hg.1⟩
  have hsup : gs fmt D ρL μ lam = sSup S := by
    have h1 : dualThreshold fmt D ρL μ lam = ((sSup S : ℝ) : EReal) := by
      rw [hdt]
      refine le_antisymm (iSup_le fun g => iSup_le fun hg => EReal.coe_le_coe_iff.2 (le_csSup hbdd hg)) ?_
      have hle : (⨆ (g : ℝ) (_ : g ∈ S), (g : EReal)) = ((gs fmt D ρL μ lam : ℝ) : EReal) := by
        rw [← hdt, el]
      rw [hle, EReal.coe_le_coe_iff]
      refine csSup_le hSne fun g hg => ?_
      have : (g : EReal) ≤ ⨆ (g : ℝ) (_ : g ∈ S), (g : EReal) :=
        le_iSup_of_le g (le_iSup_of_le hg le_rfl)
      rw [hle] at this
      exact_mod_cast this
    rw [el] at h1
    exact_mod_cast h1
  have hcl : IsClosed {g : ℝ | obj fmt D ρL μ lam g a ≤ r} := by
    unfold obj
    exact isClosed_le (by fun_prop) continuous_const
  have hsub : S ⊆ {g : ℝ | obj fmt D ρL μ lam g a ≤ r} := by
    intro g hg
    have := (dual_le D fmt ρL μ lam g hm hM r).1 hg.2 a ha
    exact_mod_cast this
  rw [hsup]
  exact closure_minimal hsub hcl (csSup_mem_closure hSne hbdd)

lemma gs_mono (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) :
    MonotoneOn (gs fmt D ρL μ) (Set.Ici 0) := by
  obtain ⟨r, hr⟩ := bench_real D fmt ρL μ hρL hμ hEL
  intro a ha b hb hab
  have := dual_threshold_monotone fmt D ρL μ hρL hμ ha hb hab
  rw [(facts fmt D ρL μ hρL hμ hEL r hr a ha).1, (facts fmt D ρL μ hρL hμ hEL r hr b hb).1] at this
  exact_mod_cast this

end Dev.Thr
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Goal
open Dev.C

variable (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]

/-- The optimizer's bid capped above everything the learner can bid. -/
noncomputable def cap (lam : ℝ) (b : ℝ≥0) : ℝ≥0 := min b (2 * lam + 1).toNNReal

lemma cap_coe (lam : ℝ) (b : ℝ≥0) (h : 0 ≤ lam) : ((cap lam b : ℝ≥0) : ℝ) = min (b : ℝ) (2 * lam + 1) := by
  unfold cap
  rw [NNReal.coe_min, Real.coe_toNNReal _ (by linarith)]

lemma lt_cap (lam x : ℝ) (b : ℝ≥0) (h : 0 ≤ lam) (hx : x ≤ lam) :
    x < ((cap lam b : ℝ≥0) : ℝ) ↔ x < (b : ℝ) := by
  rw [cap_coe lam b h, lt_min_iff]
  exact and_iff_left (by linarith)

/-- One round's Lagrangian reward at learner multiplier `lam`, bid `b`. -/
noncomputable def rew (fmt : AuctionFormat) (μ lam : ℝ) (b : ℝ≥0) (v : ValuePair) : ℝ :=
  (v.2 : ℝ) * (if lam * (v.1 : ℝ) < (b : ℝ) then 1 else 0)
    - μ * auctionPayO fmt (cap lam b) (lam * (v.1 : ℝ))

noncomputable def nxt (fmt : AuctionFormat) (ρL η lam : ℝ) (b : ℝ≥0) (v : ValuePair) : ℝ :=
  lam + η * (ρL - auctionPayL fmt b (lam * (v.1 : ℝ)))

lemma payL_hom (lam : ℝ) (hl : 0 ≤ lam) (b : ℝ≥0) (v : ValuePair) :
    0 ≤ auctionPayL fmt b (lam * (v.1 : ℝ)) ∧ auctionPayL fmt b (lam * (v.1 : ℝ)) ≤ lam * (v.1 : ℝ) := by
  have h0 : 0 ≤ lam * (v.1 : ℝ) := mul_nonneg hl v.1.2.1
  unfold auctionPayL
  split_ifs with h
  · exact ⟨le_rfl, h0⟩
  · cases fmt
    · exact ⟨h0, le_rfl⟩
    · exact ⟨b.2, not_lt.1 h⟩

lemma nxt_nonneg (ρL η lam : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1) (hl : 0 ≤ lam)
    (b : ℝ≥0) (v : ValuePair) : 0 ≤ nxt fmt ρL η lam b v ∧ nxt fmt ρL η lam b v ≤ lam + η * ρL := by
  obtain ⟨h1, h2⟩ := payL_hom fmt lam hl b v
  have h3 : lam * (v.1 : ℝ) ≤ lam := mul_le_of_le_one_right hl v.1.2.2
  unfold nxt
  constructor
  · have h4 : 0 ≤ η * (lam - auctionPayL fmt b (lam * (v.1 : ℝ))) := mul_nonneg hη₀.le (by linarith)
    have h5 : 0 ≤ (1 - η) * lam := mul_nonneg (by linarith) hl
    nlinarith [mul_pos hη₀ hρL]
  · have := mul_nonneg hη₀.le h1
    nlinarith

lemma payO_cap (μ lam : ℝ) (hl : 0 ≤ lam) (b : ℝ≥0) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ lam) :
    0 ≤ auctionPayO fmt (cap lam b) x ∧ auctionPayO fmt (cap lam b) x ≤ 2 * lam + 1 ∧
      auctionPayO fmt (cap lam b) x ≤ auctionPayO fmt b x := by
  have hc := cap_coe lam b hl
  unfold auctionPayO
  by_cases h : x < ((cap lam b : ℝ≥0) : ℝ)
  · rw [if_pos h, if_pos ((lt_cap lam x b hl hx).1 h)]
    cases fmt
    · refine ⟨(cap lam b).2, ?_, ?_⟩
      · show ((cap lam b : ℝ≥0) : ℝ) ≤ _
        rw [hc]; exact min_le_right _ _
      · show ((cap lam b : ℝ≥0) : ℝ) ≤ (b : ℝ)
        rw [hc]; exact min_le_left _ _
    · exact ⟨hx0, by simp only; linarith, le_rfl⟩
  · rw [if_neg h, if_neg (mt (lt_cap lam x b hl hx).2 h)]
    exact ⟨le_rfl, by linarith, le_rfl⟩

lemma rew_bound (μ lam : ℝ) (hμ : 0 ≤ μ) (hl : 0 ≤ lam) (b : ℝ≥0) (v : ValuePair) :
    |rew fmt μ lam b v| ≤ 1 + μ * (2 * lam + 1) := by
  have h0 : 0 ≤ lam * (v.1 : ℝ) := mul_nonneg hl v.1.2.1
  have h1 : lam * (v.1 : ℝ) ≤ lam := mul_le_of_le_one_right hl v.1.2.2
  obtain ⟨p0, p1, -⟩ := payO_cap fmt μ lam hl b _ h0 h1
  have a0 := v.2.2.1
  have a1 := v.2.2.2
  have w0 : 0 ≤ (v.2 : ℝ) * (if lam * (v.1 : ℝ) < (b : ℝ) then 1 else 0) :=
    mul_nonneg a0 (by split_ifs <;> norm_num)
  have w1 : (v.2 : ℝ) * (if lam * (v.1 : ℝ) < (b : ℝ) then 1 else 0) ≤ 1 := by
    split_ifs <;> simp [a1]
  have q0 := mul_nonneg hμ p0
  have q1 := mul_le_mul_of_nonneg_left p1 hμ
  unfold rew
  rw [abs_le]
  constructor <;> linarith

/-! The path of a bidding rule. -/

abbrev Bids := (t : ℕ) → (Fin t → ValuePair) × I → ℝ≥0

def bidP (bid : Bids) (v : ℕ → ValuePair) (t : ℕ) : ℝ≥0 := bid t ((fun i : Fin t => v i), (v t).2)

noncomputable def path (fmt : AuctionFormat) (ρL η lam : ℝ) (bid : Bids) (v : ℕ → ValuePair) : ℕ → ℝ :=
  pacingController fmt ρL η lam (bidP bid v) (fun t => (v t).1)

noncomputable def tot (fmt : AuctionFormat) (ρL η μ lam : ℝ) (bid : Bids) (τ : ℕ) (v : ℕ → ValuePair) : ℝ :=
  ∑ t ∈ Finset.range τ, rew fmt μ (path fmt ρL η lam bid v t) (bidP bid v t) (v t)

def cons (w : ValuePair) (v : ℕ → ValuePair) : ℕ → ValuePair
  | 0 => w
  | n + 1 => v n

def shift (bid : Bids) (w : ValuePair) : Bids := fun t p => bid (t + 1) (Fin.cons w p.1, p.2)

lemma bidP_cons_zero (bid : Bids) (w : ValuePair) (v : ℕ → ValuePair) :
    bidP bid (cons w v) 0 = bid 0 (Fin.elim0, w.2) := by
  unfold bidP
  congr 2
  funext i
  exact i.elim0

lemma bidP_cons_succ (bid : Bids) (w : ValuePair) (v : ℕ → ValuePair) (t : ℕ) :
    bidP bid (cons w v) (t + 1) = bidP (shift bid w) v t := by
  unfold bidP shift
  congr 2
  show (fun i : Fin (t + 1) => cons w v i) = Fin.cons w (fun i : Fin t => v i)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cons]
  · simp [cons]

lemma path_cons (fmt : AuctionFormat) (ρL η lam : ℝ) (bid : Bids) (w : ValuePair) (v : ℕ → ValuePair)
    (t : ℕ) : path fmt ρL η lam bid (cons w v) (t + 1) =
      path fmt ρL η (nxt fmt ρL η lam (bid 0 (Fin.elim0, w.2)) w) (shift bid w) v t := by
  induction t with
  | zero =>
    unfold path
    simp only [pacingController, bidP_cons_zero]
    rfl
  | succ t ih =>
    unfold path at ih ⊢
    conv_lhs => rw [pacingController]
    conv_rhs => rw [pacingController]
    rw [ih, bidP_cons_succ]
    rfl

lemma tot_cons (fmt : AuctionFormat) (ρL η μ lam : ℝ) (bid : Bids) (τ : ℕ) (w : ValuePair)
    (v : ℕ → ValuePair) :
    tot fmt ρL η μ lam bid (τ + 1) (cons w v) =
      rew fmt μ lam (bid 0 (Fin.elim0, w.2)) w +
        tot fmt ρL η μ (nxt fmt ρL η lam (bid 0 (Fin.elim0, w.2)) w) (shift bid w) τ v := by
  unfold tot
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · rw [bidP_cons_zero]
    rfl
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [path_cons, bidP_cons_succ]
    rfl

lemma path_bound (ρL η lam : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1) (hl : 0 ≤ lam)
    (bid : Bids) (v : ℕ → ValuePair) (t : ℕ) :
    0 ≤ path fmt ρL η lam bid v t ∧ path fmt ρL η lam bid v t ≤ lam + t * (η * ρL) := by
  induction t with
  | zero => simp [path, pacingController, hl]
  | succ t ih =>
    have h := nxt_nonneg fmt ρL η _ hρL hη₀ hη₁ ih.1 (bidP bid v t) (v t)
    have e : path fmt ρL η lam bid v (t + 1) =
        nxt fmt ρL η (path fmt ρL η lam bid v t) (bidP bid v t) (v t) := rfl
    rw [e]
    refine ⟨h.1, h.2.trans ?_⟩
    push_cast
    linarith [ih.2]

/-! Measurability, with a parameter. -/

section meas
variable {α : Type*} [MeasurableSpace α]

lemma meas_payL {f g : α → ℝ} {b : α → ℝ≥0} (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun a => auctionPayL fmt (b a) (g a)) := by
  unfold auctionPayL
  refine Measurable.ite (measurableSet_lt hg (measurable_coe_nnreal_real.comp hb)) measurable_const ?_
  cases fmt
  · exact hg
  · exact measurable_coe_nnreal_real.comp hb

lemma meas_payO {g : α → ℝ} {b : α → ℝ≥0} (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun a => auctionPayO fmt (b a) (g a)) := by
  unfold auctionPayO
  refine Measurable.ite (measurableSet_lt hg (measurable_coe_nnreal_real.comp hb)) ?_ measurable_const
  cases fmt
  · exact measurable_coe_nnreal_real.comp hb
  · exact hg

lemma meas_rew (μ : ℝ) {l : α → ℝ} {b : α → ℝ≥0} {v : α → ValuePair} (hl : Measurable l)
    (hb : Measurable b) (hv : Measurable v) : Measurable (fun a => rew fmt μ (l a) (b a) (v a)) := by
  have hx : Measurable (fun a => l a * ((v a).1 : ℝ)) := hl.mul (meas_vL.comp hv)
  unfold rew
  refine ((meas_vO.comp hv).mul (Measurable.ite (measurableSet_lt hx (measurable_coe_nnreal_real.comp hb))
    measurable_const measurable_const)).sub (measurable_const.mul ?_)
  refine meas_payO fmt ?_ hx
  exact hb.min ((measurable_const.mul hl).add measurable_const).real_toNNReal

lemma meas_path (ρL η : ℝ) {l : α → ℝ} {bid : α → Bids} {v : α → ℕ → ValuePair} (hl : Measurable l)
    (hb : ∀ t, Measurable (fun a => bidP (bid a) (v a) t)) (hv : Measurable v) (t : ℕ) :
    Measurable (fun a => path fmt ρL η (l a) (bid a) (v a) t) := by
  induction t with
  | zero => exact hl
  | succ t ih =>
    have hx : Measurable (fun a => path fmt ρL η (l a) (bid a) (v a) t * ((v a t).1 : ℝ)) :=
      ih.mul (meas_vL.comp ((measurable_pi_apply t).comp hv))
    show Measurable (fun a => path fmt ρL η (l a) (bid a) (v a) t + η * (ρL -
      auctionPayL fmt (bidP (bid a) (v a) t) (path fmt ρL η (l a) (bid a) (v a) t * ((v a t).1 : ℝ))))
    exact ih.add (measurable_const.mul (measurable_const.sub (meas_payL fmt (f := l) (hb t) hx)))

lemma meas_tot (ρL η μ : ℝ) {l : α → ℝ} {bid : α → Bids} {v : α → ℕ → ValuePair} (hl : Measurable l)
    (hb : ∀ t, Measurable (fun a => bidP (bid a) (v a) t)) (hv : Measurable v) (τ : ℕ) :
    Measurable (fun a => tot fmt ρL η μ (l a) (bid a) τ (v a)) := by
  unfold tot
  exact Finset.measurable_sum _ fun t _ => meas_rew fmt μ (meas_path fmt ρL η hl hb hv t) (hb t)
    ((measurable_pi_apply t).comp hv)

end meas

lemma tot_bound (ρL η μ lam : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1) (hμ : 0 ≤ μ) (hl : 0 ≤ lam)
    (bid : Bids) (v : ℕ → ValuePair) (τ : ℕ) :
    |tot fmt ρL η μ lam bid τ v| ≤ τ * (1 + μ * (2 * (lam + τ * (η * ρL)) + 1)) := by
  unfold tot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ t ∈ Finset.range τ, |rew fmt μ (path fmt ρL η lam bid v t) (bidP bid v t) (v t)| ≤
      1 + μ * (2 * (lam + τ * (η * ρL)) + 1) := by
    intro t ht
    have hp := path_bound fmt ρL η lam hρL hη₀ hη₁ hl bid v t
    refine (rew_bound fmt μ _ hμ hp.1 _ _).trans ?_
    have h1 : (t : ℝ) * (η * ρL) ≤ τ * (η * ρL) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 ht).le) (mul_nonneg hη₀.le hρL.le)
    have h2 : 2 * path fmt ρL η lam bid v t + 1 ≤ 2 * (lam + τ * (η * ρL)) + 1 := by linarith [hp.2]
    have := mul_le_mul_of_nonneg_left h2 hμ
    linarith
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma meas_cons : Measurable (fun p : ValuePair × (ℕ → ValuePair) => cons p.1 p.2) := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

instance : IsProbabilityMeasure (pathLaw D) := by unfold pathLaw; infer_instance

lemma map_cons : (D.prod (pathLaw D)).map (fun p => cons p.1 p.2) = pathLaw D := by
  unfold pathLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hms : MeasurableSet (Set.pi (↑s) t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply meas_cons hms]
  set s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  have hpre : (fun p : ValuePair × (ℕ → ValuePair) => cons p.1 p.2) ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (↑s') (fun n => t (n + 1)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hs', Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun n hn => h (n + 1) hn⟩
      split_ifs with h0
      · exact h 0 h0
      · exact Set.mem_univ _
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => rw [if_pos hi] at h0; exact h0
      | succ n => exact h1 n hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht _)]
  have himg : s'.image Nat.succ = s.erase 0 := by
    ext i
    simp only [Finset.mem_image, hs', Finset.mem_preimage, Finset.mem_erase]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨Nat.succ_ne_zero n, hn⟩
    · rintro ⟨h0, hi⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact ⟨n, hi, rfl⟩
  have hprod : (∏ n ∈ s', D (t (n + 1))) = ∏ i ∈ s.erase 0, D (t i) := by
    rw [← himg, Finset.prod_image Nat.succ_injective.injOn]
  rw [hprod]
  split_ifs with h0
  · exact Finset.mul_prod_erase s (fun i => D (t i)) h0
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

lemma integral_split (f : (ℕ → ValuePair) → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ v, |f v| ≤ B) :
    Integrable (fun w => ∫ v, f (cons w v) ∂(pathLaw D)) D ∧
      (∫ v, f v ∂(pathLaw D)) = ∫ w, (∫ v, f (cons w v) ∂(pathLaw D)) ∂D := by
  have hi : Integrable (fun p : ValuePair × (ℕ → ValuePair) => f (cons p.1 p.2)) (D.prod (pathLaw D)) :=
    Integrable.of_bound (C := B) (hf.comp meas_cons).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
  refine ⟨hi.integral_prod_left, ?_⟩
  conv_lhs => rw [← map_cons D]
  rw [integral_map meas_cons.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hi

/-! The Bellman value. -/

lemma bell_nonneg (ρL η μ : ℝ) (τ : ℕ) (lam : ℝ) : 0 ≤ bellmanValue fmt D ρL η μ τ lam := by
  cases τ with
  | zero => simp [bellmanValue]
  | succ τ =>
    rw [bellmanValue]
    refine le_trans ?_ (le_iSup _ (cst 0))
    have h : ∀ v : ValuePair, ¬ ((v.1 : ℝ) < 0) := fun v => not_lt.mpr v.1.2.1
    have h1 : expValue D (cst 0) = 0 := by
      unfold expValue roundValue cst; simp [h]
    have h2 : expPayO fmt D (cst 0) = 0 := by
      unfold expPayO roundPayO auctionPayO cst; simp [h]
    rw [h1, h2]
    simp
    exact EReal.coe_ennreal_nonneg _

/-- The fake value realizing a bid `b(v_O)` at multiplier `lam`. -/
lemma exists_fake (ρL η μ lam : ℝ) (hμ : 0 ≤ μ) (hl : 0 ≤ lam) (b : I → ℝ≥0) (hb : Measurable b) :
    ∃ a : FakeValue, ∃ M : ℝ, 1 ≤ M ∧ Bdd M a ∧
      (∀ v, rew fmt μ lam (b v.2) v ≤ roundValue (a.toFun v.2) v - μ * lam * roundPayO fmt (a.toFun v.2) v) ∧
      (∀ v, nextPacing ρL η lam (roundPayL fmt (a.toFun v.2) v) = nxt fmt ρL η lam (b v.2) v) := by
  rcases hl.eq_or_lt with h0 | hpos
  · refine ⟨cst 2, 2, one_le_two, bdd_cst _ _ (by norm_num), fun v => ?_, fun v => ?_⟩
    · have hv : (v.1 : ℝ) < (((cst 2).toFun v.2 : ℝ≥0) : ℝ) := by
        show (v.1 : ℝ) < ((2 : ℝ≥0) : ℝ)
        have := v.1.2.2
        norm_num; linarith
      have h1 : roundValue ((cst 2).toFun v.2) v = (v.2 : ℝ) := by
        unfold roundValue; rw [if_pos hv, mul_one]
      rw [h1, ← h0, mul_zero, zero_mul, sub_zero]
      unfold rew
      have h2 := (payO_cap fmt μ 0 le_rfl (b v.2) 0 le_rfl le_rfl).1
      have h3 := mul_nonneg hμ h2
      rw [zero_mul]
      have h4 : (v.2 : ℝ) * (if (0:ℝ) < (b v.2 : ℝ) then 1 else 0) ≤ (v.2 : ℝ) := by
        have := v.2.2.1
        split_ifs <;> simp [this]
      linarith
    · unfold nextPacing nxt
      rw [← h0]
      have : auctionPayL fmt (b v.2) (0 * (v.1 : ℝ)) = 0 := by
        have h := payL_hom fmt 0 le_rfl (b v.2) v
        have h2 := h.2
        rw [zero_mul] at h h2 ⊢
        exact le_antisymm h2 h.1
      rw [this]
      ring
  · set a : FakeValue := ⟨fun x => cap lam (b x) / lam.toNNReal,
      (hb.min measurable_const).div_const _⟩ with ha
    have hac : ∀ x, ((a.toFun x : ℝ≥0) : ℝ) = ((cap lam (b x) : ℝ≥0) : ℝ) / lam := by
      intro x
      show ((cap lam (b x) / lam.toNNReal : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_div, Real.coe_toNNReal lam hl]
    have hmul : ∀ x, lam * ((a.toFun x : ℝ≥0) : ℝ) = ((cap lam (b x) : ℝ≥0) : ℝ) := by
      intro x; rw [hac]; field_simp
    have hlt : ∀ v : ValuePair, (v.1 : ℝ) < ((a.toFun v.2 : ℝ≥0) : ℝ) ↔
        lam * (v.1 : ℝ) < ((cap lam (b v.2) : ℝ≥0) : ℝ) := by
      intro v
      rw [← hmul]
      exact (mul_lt_mul_iff_right₀ hpos).symm
    have hlt' : ∀ v : ValuePair, lam * (v.1 : ℝ) < ((cap lam (b v.2) : ℝ≥0) : ℝ) ↔
        lam * (v.1 : ℝ) < (b v.2 : ℝ) := fun v =>
      lt_cap lam _ _ hl (mul_le_of_le_one_right hl v.1.2.2)
    refine ⟨a, max 1 ((2 * lam + 1) / lam), le_max_left _ _, fun x => ?_, fun v => ?_, fun v => ?_⟩
    · rw [hac]
      refine le_trans ?_ (le_max_right _ _)
      refine div_le_div_of_nonneg_right ?_ hl
      rw [cap_coe _ _ hl]; exact min_le_right _ _
    · have h1 : roundValue (a.toFun v.2) v =
          (v.2 : ℝ) * (if lam * (v.1 : ℝ) < (b v.2 : ℝ) then 1 else 0) := by
        unfold roundValue
        simp only [hlt v, hlt' v]
      have h2 : lam * roundPayO fmt (a.toFun v.2) v =
          auctionPayO fmt (cap lam (b v.2)) (lam * (v.1 : ℝ)) := by
        unfold roundPayO auctionPayO
        by_cases h : (v.1 : ℝ) < ((a.toFun v.2 : ℝ≥0) : ℝ)
        · rw [if_pos h, if_pos ((hlt v).1 h)]
          cases fmt
          · exact hmul _
          · rfl
        · rw [if_neg h, if_neg (mt (hlt v).2 h), mul_zero]
      rw [mul_assoc, h2, h1]
      exact le_rfl
    · have h3 : lam * roundPayL fmt (a.toFun v.2) v = auctionPayL fmt (b v.2) (lam * (v.1 : ℝ)) := by
        have hx : lam * (v.1 : ℝ) ≤ lam := mul_le_of_le_one_right hl v.1.2.2
        have hcap : auctionPayL fmt (cap lam (b v.2)) (lam * (v.1 : ℝ)) =
            auctionPayL fmt (b v.2) (lam * (v.1 : ℝ)) := by
          unfold auctionPayL
          by_cases h : lam * (v.1 : ℝ) < (b v.2 : ℝ)
          · rw [if_pos h, if_pos ((hlt' v).2 h)]
          · rw [if_neg h, if_neg (mt (hlt' v).1 h)]
            have : cap lam (b v.2) = b v.2 := by
              refine min_eq_left ?_
              have : (b v.2 : ℝ) ≤ ((2 * lam + 1).toNNReal : ℝ) := by
                rw [Real.coe_toNNReal _ (by linarith)]
                linarith [not_lt.1 h]
              exact_mod_cast this
            rw [this]
        rw [← hcap]
        unfold roundPayL auctionPayL
        by_cases h : (v.1 : ℝ) < ((a.toFun v.2 : ℝ≥0) : ℝ)
        · rw [if_pos h, if_pos ((hlt v).1 h), mul_zero]
        · rw [if_neg h, if_neg (mt (hlt v).2 h)]
          cases fmt
          · rfl
          · exact hmul _
      unfold nextPacing nxt
      rw [h3]

/-- The expected capped Lagrangian reward of any bidding rule is at most the Bellman value. -/
lemma tot_le_bellman (ρL η μ : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1) (hμ : 0 ≤ μ)
    (Bv : ℕ → ℝ → ℝ) (hBv : ∀ τ lam, 0 ≤ lam → bellmanValue fmt D ρL η μ τ lam ≤ (Bv τ lam : EReal))
    (Bu : ℕ → ℝ) (hBu : ∀ τ lam, 0 ≤ lam → Bv τ lam ≤ Bu τ) :
    ∀ (τ : ℕ) (lam : ℝ), 0 ≤ lam → ∀ bid : Bids, (∀ t, Measurable (bid t)) →
      (∫ v, tot fmt ρL η μ lam bid τ v ∂(pathLaw D)) ≤ (bellmanValue fmt D ρL η μ τ lam).toReal := by
  have htop : ∀ τ lam, 0 ≤ lam → bellmanValue fmt D ρL η μ τ lam ≠ ⊤ := fun τ lam hl =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hBv τ lam hl)
  have hbot : ∀ τ lam, bellmanValue fmt D ρL η μ τ lam ≠ ⊥ := fun τ lam =>
    (EReal.bot_lt_zero.trans_le (bell_nonneg fmt D ρL η μ τ lam)).ne'
  intro τ
  induction τ with
  | zero =>
    intro lam _ bid _
    simp [tot, bellmanValue]
  | succ τ ih =>
    intro lam hl bid hbid
    set b : I → ℝ≥0 := fun x => bid 0 (Fin.elim0, x) with hbdef
    have hb : Measurable b := (hbid 0).comp (measurable_const.prodMk measurable_id)
    obtain ⟨a, M, hM, ha, hrew, hnext⟩ := exists_fake fmt ρL η μ lam hμ hl b hb
    have hbidm : ∀ (bid : Bids), (∀ t, Measurable (bid t)) → ∀ t,
        Measurable (fun v : ℕ → ValuePair => bidP bid v t) := by
      intro bid hbid t
      exact (hbid t).comp ((measurable_pi_lambda _ fun i : Fin t => measurable_pi_apply (i : ℕ)).prodMk
        (measurable_snd.comp (measurable_pi_apply t)))
    have hsm : ∀ w : ValuePair, ∀ t, Measurable (shift bid w t) := by
      intro w t
      refine (hbid (t + 1)).comp (Measurable.prodMk ?_ measurable_snd)
      refine measurable_pi_lambda _ fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_fst
    have hmt : Measurable (tot fmt ρL η μ lam bid (τ + 1)) :=
      meas_tot fmt ρL η μ (α := ℕ → ValuePair) (l := fun _ => lam) (bid := fun _ => bid) (v := id)
        measurable_const (hbidm bid hbid) measurable_id (τ + 1)
    obtain ⟨hFi, hsplit⟩ := integral_split D _ hmt _
      (fun v => tot_bound fmt ρL η μ lam hρL hη₀ hη₁ hμ hl bid v (τ + 1))
    rw [hsplit]
    -- the inner integral
    set F : ValuePair → ℝ := fun w => ∫ v, tot fmt ρL η μ lam bid (τ + 1) (cons w v) ∂(pathLaw D) with hF
    set R : ValuePair → ℝ := fun w => (bellmanValue fmt D ρL η μ τ (nxt fmt ρL η lam (b w.2) w)).toReal with hR
    have hnn : ∀ w, 0 ≤ nxt fmt ρL η lam (b w.2) w := fun w =>
      (nxt_nonneg fmt ρL η lam hρL hη₀ hη₁ hl _ _).1
    have hR0 : ∀ w, 0 ≤ R w := fun w => EReal.toReal_nonneg (bell_nonneg fmt D _ _ _ _ _)
    have hRu : ∀ w, R w ≤ Bu τ := by
      intro w
      have h1 := EReal.toReal_le_toReal (hBv τ _ (hnn w)) (hbot _ _) (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at h1
      exact h1.trans (hBu τ _ (hnn w))
    have hFle : ∀ w, F w - rew fmt μ lam (b w.2) w ≤ R w := by
      intro w
      have hm' : Measurable (tot fmt ρL η μ (nxt fmt ρL η lam (b w.2) w) (shift bid w) τ) :=
        meas_tot fmt ρL η μ (α := ℕ → ValuePair) (l := fun _ => nxt fmt ρL η lam (b w.2) w)
          (bid := fun _ => shift bid w) (v := id) measurable_const (hbidm _ (hsm w)) measurable_id τ
      have hi : Integrable (tot fmt ρL η μ (nxt fmt ρL η lam (b w.2) w) (shift bid w) τ) (pathLaw D) :=
        Integrable.of_bound hm'.aestronglyMeasurable _ (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs]
          exact tot_bound fmt ρL η μ _ hρL hη₀ hη₁ hμ (hnn w) _ v τ)
      have e : F w = rew fmt μ lam (b w.2) w +
          ∫ v, tot fmt ρL η μ (nxt fmt ρL η lam (b w.2) w) (shift bid w) τ v ∂(pathLaw D) := by
        have : ∀ v, tot fmt ρL η μ lam bid (τ + 1) (cons w v) = rew fmt μ lam (b w.2) w +
            tot fmt ρL η μ (nxt fmt ρL η lam (b w.2) w) (shift bid w) τ v := fun v =>
          tot_cons fmt ρL η μ lam bid τ w v
        simp only [hF, this]
        rw [integral_add (integrable_const _) hi]
        simp
      rw [e, add_sub_cancel_left]
      exact ih _ (hnn w) _ (hsm w)
    -- Bellman recursion
    set Iv : ℝ≥0∞ := ∫⁻ w, (bellmanValue fmt D ρL η μ τ
      (nextPacing ρL η lam (roundPayL fmt (a.toFun w.2) w))).toENNReal ∂D with hIv
    have hpt : ∀ w, (bellmanValue fmt D ρL η μ τ
        (nextPacing ρL η lam (roundPayL fmt (a.toFun w.2) w))).toENNReal = ENNReal.ofReal (R w) := by
      intro w
      rw [hnext w, EReal.toENNReal_of_ne_top (htop τ _ (hnn w))]
    have hIvtop : Iv ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (Bu τ) ∂D) (by simp) (lintegral_mono fun w => ?_)
      rw [hpt]
      exact ENNReal.ofReal_le_ofReal (hRu w)
    have hstep : ((U D a - μ * lam * Q fmt D a + Iv.toReal : ℝ) : EReal) ≤
        bellmanValue fmt D ρL η μ (τ + 1) lam := by
      conv_rhs => rw [bellmanValue]
      refine le_trans (le_of_eq ?_) (le_iSup _ a)
      have hm : 0 ≤ μ * lam := mul_nonneg hμ hl
      rw [← hIv, expValue_eq, expPayO_eq D fmt hM ha, ← ENNReal.ofReal_mul hm,
        EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
        max_eq_left (U_nonneg D a), max_eq_left (mul_nonneg hm (Q_nonneg D fmt a)),
        ← EReal.coe_ennreal_toReal hIvtop, ← EReal.coe_sub, ← EReal.coe_add]
    have hstep' := EReal.toReal_le_toReal hstep (EReal.coe_ne_bot _) (htop _ _ hl)
    rw [EReal.toReal_coe] at hstep'
    refine le_trans ?_ hstep'
    -- integrate
    have hrm : Measurable (fun w : ValuePair => rew fmt μ lam (b w.2) w) :=
      meas_rew fmt μ measurable_const (hb.comp measurable_snd) measurable_id
    have hri : Integrable (fun w : ValuePair => rew fmt μ lam (b w.2) w) D :=
      Integrable.of_bound (C := 1 + μ * (2 * lam + 1)) hrm.aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs]; exact rew_bound fmt μ lam hμ hl _ _)
    have h1 : (∫ w, rew fmt μ lam (b w.2) w ∂D) ≤ U D a - μ * lam * Q fmt D a := by
      have e : U D a - μ * lam * Q fmt D a =
          ∫ v, (roundValue (a.toFun v.2) v - μ * lam * roundPayO fmt (a.toFun v.2) v) ∂D := by
        rw [integral_sub (int_U D a) ((int_Q D fmt hM ha).const_mul _), integral_const_mul]; rfl
      rw [e]
      exact integral_mono hri ((int_U D a).sub ((int_Q D fmt hM ha).const_mul _)) hrew
    have h2 : (∫ w, (F w - rew fmt μ lam (b w.2) w) ∂D) ≤ Iv.toReal := by
      have hi : Integrable (fun w => F w - rew fmt μ lam (b w.2) w) D := hFi.sub hri
      have h3 : (∫⁻ w, ENNReal.ofReal (F w - rew fmt μ lam (b w.2) w) ∂D) ≤ Iv := by
        refine lintegral_mono fun w => ?_
        rw [hpt]
        exact ENNReal.ofReal_le_ofReal (hFle w)
      have h4 : (∫ w, (F w - rew fmt μ lam (b w.2) w) ∂D) ≤
          ∫ w, max (F w - rew fmt μ lam (b w.2) w) 0 ∂D :=
        integral_mono hi hi.pos_part (fun w => le_max_left _ _)
      refine h4.trans ?_
      have h5 : (∫ w, max (F w - rew fmt μ lam (b w.2) w) 0 ∂D) =
          (∫⁻ w, ENNReal.ofReal (max (F w - rew fmt μ lam (b w.2) w) 0) ∂D).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => le_max_right _ _)
          hi.pos_part.aestronglyMeasurable
      rw [h5]
      refine ENNReal.toReal_mono hIvtop (le_trans (lintegral_mono fun w => ?_) h3)
      simp [ENNReal.ofReal_max]
    rw [integral_sub hFi hri] at h2
    linarith

/-! The pointwise bound by the optimizer's mean value, and nonnegativity of `OPT`. -/

lemma value_le (ρL η lam₁ : ℝ) {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (π : OptimizerPolicy S) (T : ℕ) :
    expectedOptimizerValue fmt D ρL η lam₁ ν π T ≤ (T : ℝ≥0∞) * ENNReal.ofReal (meanOptimizerValue D) := by
  unfold expectedOptimizerValue
  have h1 : ∀ ω : S × (ℕ → ValuePair), ENNReal.ofReal (runValue fmt ρL η lam₁ π T ω.1 ω.2) ≤
      ∑ t ∈ Finset.range T, ENNReal.ofReal ((ω.2 t).2 : ℝ) := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => (ω.2 t).2.2.1)]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun t _ => ?_)
    have := (ω.2 t).2.2.1
    split_ifs <;> simp [this]
  refine (lintegral_mono h1).trans ?_
  have hm : ∀ t : ℕ, Measurable (fun ω : S × (ℕ → ValuePair) => ENNReal.ofReal ((ω.2 t).2 : ℝ)) := fun t =>
    (meas_vO.comp ((measurable_pi_apply t).comp measurable_snd)).ennreal_ofReal
  rw [lintegral_finsetSum _ (fun t _ => hm t)]
  have h2 : ∀ t : ℕ, (∫⁻ ω : S × (ℕ → ValuePair), ENNReal.ofReal ((ω.2 t).2 : ℝ) ∂(ν.prod (pathLaw D)))
      = ENNReal.ofReal (meanOptimizerValue D) := by
    intro t
    have hf : Measurable (fun v : ValuePair => ENNReal.ofReal (v.2 : ℝ)) := meas_vO.ennreal_ofReal
    have hmp : MeasurePreserving (fun ω : S × (ℕ → ValuePair) => ω.2 t) (ν.prod (pathLaw D)) D := by
      have h3 : MeasurePreserving (fun v : ℕ → ValuePair => v t) (pathLaw D) D :=
        measurePreserving_eval_infinitePi (fun _ : ℕ => D) t
      exact h3.comp measurePreserving_snd
    rw [← lint_vO, ← hmp.lintegral_comp hf]
  simp only [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_rfl

lemma opt_nonneg (ρL ρO : ℝ) (hρL : 0 < ρL) (hρO : 0 < ρO) (hEL : 0 < meanLearnerValue D) :
    0 ≤ bseValue fmt D ρL ρO := by
  obtain ⟨δ, hδ, hδ1, hP, hcost⟩ := small_bid D fmt ρL hρL hEL ρO hρO
  set ld := ρL / P fmt D (cst δ) with hld
  have hld0 : 0 ≤ ld := div_nonneg hρL.le hP.le
  have hb : Bdd 1 (cst δ) := bdd_cst _ _ hδ1
  obtain ⟨-, hv2, hv3⟩ := rand_mix D fmt 1 zero_le_one le_rfl (cst δ) (cst δ) le_rfl hb hb
  simp only [one_mul, sub_self, zero_mul, add_zero] at hv2 hv3
  set V0 := mixV 1 zero_le_one le_rfl (cst δ) (cst δ) with hV0
  have hL : ENNReal.ofReal ρL ≤ ENNReal.ofReal ld * randPayL fmt D V0 := by
    rw [hv3, ← ENNReal.ofReal_mul hld0, hld, div_mul_cancel₀ _ hP.ne']
  have hf : BSEFeasible fmt D ρL ρO 1 V0 V0 ld ld := by
    refine ⟨zero_le_one, le_rfl, hld0, hld0, ?_, hL, hL⟩
    rw [one_mul, sub_self, zero_mul, ENNReal.ofReal_zero, zero_mul, add_zero, hv2,
      ← ENNReal.ofReal_mul hld0]
    exact ENNReal.ofReal_le_ofReal hcost.le
  unfold bseValue
  refine le_iSup_of_le 1 (le_iSup_of_le V0 (le_iSup_of_le V0 (le_iSup_of_le ld (le_iSup_of_le ld
    (le_iSup_of_le hf ?_)))))
  exact EReal.coe_ennreal_nonneg _

end Dev.Goal

open Dev.C Dev.Goal Dev.Thr in
theorem chk_pacing_non_manipulability (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL ρO ε : ℝ) (hρL : 0 < ρL) (hρO : 0 < ρO) (hε : 0 < ε) (hgap : ValueGap D ε)
    (hEL : 0 < meanLearnerValue D) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (T : ℕ) (η lam₁ : ℝ), 0 < T → 0 < η → η < 1 → 0 ≤ lam₁ → lam₁ ≤ ρL →
        ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
          (π : OptimizerPolicy S), OptimizerBudgetFeasible fmt D ρL ρO η lam₁ ν π T →
          ((expectedOptimizerValue fmt D ρL η lam₁ ν π T : ℝ≥0∞) : EReal) ≤
            ((T : ℝ) : EReal) * bseValue fmt D ρL ρO +
              ((C * ((T : ℝ) * Real.sqrt η + 1 / η) : ℝ) : EReal)) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → ∀ (T : ℕ) (η lam₁ : ℝ), 0 < T → 0 < η → η < 1 →
        a * (T : ℝ) ^ (-(2 / 3) : ℝ) ≤ η → η ≤ b * (T : ℝ) ^ (-(2 / 3) : ℝ) → 0 ≤ lam₁ → lam₁ ≤ ρL →
        ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
          (π : OptimizerPolicy S), OptimizerBudgetFeasible fmt D ρL ρO η lam₁ ν π T →
          ((expectedOptimizerValue fmt D ρL η lam₁ ν π T : ℝ≥0∞) : EReal) ≤
            ((T : ℝ) : EReal) * bseValue fmt D ρL ρO +
              ((C * (Real.sqrt b + 1 / a) * (T : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) := by
  have hOPT0 := opt_nonneg fmt D ρL ρO hρL hρO hEL
  -- first part
  have main : ∃ C : ℝ, 0 ≤ C ∧
      (∀ (T : ℕ) (η lam₁ : ℝ), 0 < T → 0 < η → η < 1 → 0 ≤ lam₁ → lam₁ ≤ ρL →
        ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
          (π : OptimizerPolicy S), OptimizerBudgetFeasible fmt D ρL ρO η lam₁ ν π T →
          ((expectedOptimizerValue fmt D ρL η lam₁ ν π T : ℝ≥0∞) : EReal) ≤
            ((T : ℝ) : EReal) * bseValue fmt D ρL ρO +
              ((C * ((T : ℝ) * Real.sqrt η + 1 / η) : ℝ) : EReal)) := by
    have drop : ∀ (T : ℕ) (x : EReal) (y : ℝ), x ≤ (y : EReal) →
        x ≤ ((T : ℝ) : EReal) * bseValue fmt D ρL ρO + (y : EReal) := by
      intro T x y h
      refine h.trans (le_add_of_nonneg_left ?_)
      exact mul_nonneg (by exact_mod_cast Nat.cast_nonneg (α := ℝ) T) hOPT0
    have coe_le : ∀ (x : ℝ≥0∞) (y : ℝ), 0 ≤ y → x ≤ ENNReal.ofReal y → (x : EReal) ≤ (y : EReal) := by
      intro x y hy h
      have := EReal.coe_ennreal_le_coe_ennreal_iff.2 h
      rwa [EReal.coe_ennreal_ofReal, max_eq_left hy] at this
    -- trivial regime
    have triv : ∀ (C : ℝ), 2 ≤ C → ∀ (T : ℕ) (η lam₁ : ℝ), 0 < η → 1 / 4 ≤ η →
        ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] (π : OptimizerPolicy S),
        ((expectedOptimizerValue fmt D ρL η lam₁ ν π T : ℝ≥0∞) : EReal) ≤
            ((T : ℝ) : EReal) * bseValue fmt D ρL ρO +
              ((C * ((T : ℝ) * Real.sqrt η + 1 / η) : ℝ) : EReal) := by
      intro C hC T η lam₁ hη h4 S _ ν _ π
      have hsq : (1 : ℝ) / 2 ≤ Real.sqrt η := by
        have : Real.sqrt (1 / 4) = 1 / 2 := by
          rw [show (1:ℝ)/4 = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← this]
        exact Real.sqrt_le_sqrt h4
      have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      have h1 : (T : ℝ) ≤ C * ((T : ℝ) * Real.sqrt η + 1 / η) := by
        have h2 : (T : ℝ) ≤ 2 * ((T : ℝ) * Real.sqrt η + 1 / η) := by
          have := mul_le_mul_of_nonneg_left hsq hT
          have : 0 ≤ 1 / η := by positivity
          linarith
        refine h2.trans (mul_le_mul_of_nonneg_right hC ?_)
        positivity
      refine drop T _ _ (coe_le _ _ (hT.trans h1) ?_)
      refine (value_le fmt D ρL η lam₁ ν π T).trans ?_
      have h3 : meanOptimizerValue D ≤ 1 := by
        have := integral_mono (int_vO D) (integrable_const (1:ℝ)) (fun v => v.2.2.2)
        simpa [meanOptimizerValue] using this
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hT]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ h1)
      exact mul_le_of_le_one_right hT h3
    rcases (meanO_nonneg D).eq_or_lt with hEO | hEO
    · refine ⟨2, by norm_num, fun T η lam₁ _ hη _ _ _ S _ ν _ π _ => ?_⟩
      have hy : 0 ≤ 2 * ((T : ℝ) * Real.sqrt η + 1 / η) := by
        have : 0 ≤ 1 / η := by positivity
        have : 0 ≤ (T : ℝ) * Real.sqrt η := mul_nonneg (Nat.cast_nonneg T) (Real.sqrt_nonneg _)
        linarith
      refine drop T _ _ (coe_le _ _ hy ?_)
      refine (value_le fmt D ρL η lam₁ ν π T).trans ?_
      rw [← hEO, ENNReal.ofReal_zero, mul_zero]
      exact zero_le
    obtain ⟨μ, hμ, hopt, -⟩ := bse_strong_duality fmt D ρL ρO hρL hρO hEL hEO
    obtain ⟨r, hr⟩ := bench_real D fmt ρL μ hρL hμ hEL
    obtain ⟨lb, hlb, hlbz⟩ := dual_threshold_eventually_zero fmt D ρL μ hρL hμ hEL (Or.inl ⟨ε, hε, hgap⟩)
    have F := facts fmt D ρL μ hρL hμ hEL r hr
    set g0 := gs fmt D ρL μ 0 with hg0
    have hg00 : g0 ≤ 0 := (F 0 le_rfl).2.2.1
    set B := max lb ρL with hB
    have hBρ : ρL ≤ B := le_max_right _ _
    have hB0 : 0 ≤ B := hρL.le.trans hBρ
    have hBz : dualThreshold fmt D ρL μ B = 0 := by
      have h1 : gs fmt D ρL μ lb = 0 := by
        show (dualThreshold fmt D ρL μ lb).toReal = 0
        rw [hlbz]; rfl
      have h2 := gs_mono fmt D ρL μ hρL hμ hEL hlb hB0 (le_max_left _ _)
      have h3 := (F B hB0).2.2.1
      have h4 : gs fmt D ρL μ B = 0 := le_antisymm h3 (h1 ▸ h2)
      rw [(F B hB0).1, h4]; rfl
    set K := (ρL ^ 2 + 4 * B ^ 2) * (-g0) with hK
    have hK0 : 0 ≤ K := mul_nonneg (by positivity) (by linarith)
    have hBg : 0 ≤ B * (-g0) := mul_nonneg hB0 (by linarith)
    set C := max 2 (μ + K + B * (-g0)) with hC
    have hC2 : 2 ≤ C := le_max_left _ _
    refine ⟨C, by linarith, fun T η lam₁ hT hη hη1 hl hlρ S _ ν _ π hfeas => ?_⟩
    rcases le_or_gt (1 / 4) η with h4 | h4
    · exact triv C hC2 T η lam₁ hη h4 S ν π
    set sig := Real.sqrt η with hsig
    have hsig0 : 0 < sig := Real.sqrt_pos.2 hη
    have hsq : sig ^ 2 = η := Real.sq_sqrt hη.le
    have hcert := smoothed_potential_certificate fmt D ρL η μ sig B hρL hη hη1 hμ hsig0 hEL hBρ hBz
    have hrt : (lagrangianBenchmark fmt D ρL μ).toReal = r := by rw [hr]; rfl
    have hg0t : (dualThreshold fmt D ρL μ 0).toReal = g0 := rfl
    rw [hrt, hg0t] at hcert
    set Λ := (B - η * ρL) / (1 - η) with hΛ
    set A := r + μ * sig - η * ((ρL ^ 2 + Λ ^ 2) / sig) * g0 with hA
    set G := smoothedPotential fmt D ρL μ sig with hG
    -- bounds on `G`
    obtain ⟨S1, ⟨-, S2⟩, S3, -, -⟩ := smoothed_dual_properties fmt D ρL μ sig hρL hμ hEL hsig0
    set s := smoothedThreshold fmt D ρL μ sig with hs
    have hspos : ∀ x, 0 ≤ x → g0 ≤ s x ∧ s x ≤ 0 := by
      intro x hx
      have h := S2 x hx
      rw [(F 0 le_rfl).1, EReal.coe_le_coe_iff] at h
      exact h
    have hszero : ∀ x, B ≤ x → s x = 0 := by
      intro x hx
      have hx0 : 0 ≤ x := hB0.trans hx
      refine S3 x hx0 ?_
      have h1 : gs fmt D ρL μ B = 0 := by
        show (dualThreshold fmt D ρL μ B).toReal = 0
        rw [hBz]; rfl
      have h2 := gs_mono fmt D ρL μ hρL hμ hEL hB0 hx0 hx
      have h3 := (F x hx0).2.2.1
      have h4 : gs fmt D ρL μ x = 0 := le_antisymm h3 (h1 ▸ h2)
      rw [(F x hx0).1, h4]; rfl
    have hGle : ∀ x, 0 ≤ x → G x ≤ B * (-g0) := by
      intro x hx
      show -(∫ y in Set.Ici x, s y) ≤ B * (-g0)
      have hint : IntegrableOn s (Set.Ico 0 B) := by
        have : IntegrableOn s (Set.Icc 0 B) :=
          (S1.mono fun y hy => hy.1).integrableOn_isCompact isCompact_Icc
        exact this.mono_set Set.Ico_subset_Icc_self
      have hdom : ∀ y ∈ Set.Ici x, (Set.Ico 0 B).indicator (fun _ => g0) y ≤ s y := by
        intro y hy
        have hy0 : 0 ≤ y := le_trans hx hy
        by_cases h : y ∈ Set.Ico 0 B
        · rw [Set.indicator_of_mem h]; exact (hspos y hy0).1
        · rw [Set.indicator_of_notMem h]
          have : B ≤ y := not_lt.1 fun h' => h ⟨hy0, h'⟩
          rw [hszero y this]
      have hsint : IntegrableOn s (Set.Ici x) := by
        have h1 : Integrable ((Set.Ico 0 B).indicator s) := hint.integrable_indicator measurableSet_Ico
        refine (h1.integrableOn (s := Set.Ici x)).congr_fun (fun y hy => ?_) measurableSet_Ici
        have hy0 : 0 ≤ y := le_trans hx hy
        by_cases h : y ∈ Set.Ico 0 B
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]
          have : B ≤ y := not_lt.1 fun h' => h ⟨hy0, h'⟩
          rw [hszero y this]
      have hci : Integrable ((Set.Ico 0 B).indicator (fun _ : ℝ => g0)) :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
      have h2 := setIntegral_mono_on hci.integrableOn hsint measurableSet_Ici hdom
      have h3 : B * g0 ≤ ∫ y in Set.Ici x, (Set.Ico 0 B).indicator (fun _ : ℝ => g0) y := by
        have h4 : (∫ y, (Set.Ico 0 B).indicator (fun _ : ℝ => g0) y) = B * g0 := by
          rw [integral_indicator_const g0 measurableSet_Ico]
          simp [hB0, Real.volume_real_Ico_of_le hB0]
        have h5 : (∫ y, (Set.Ico 0 B).indicator (fun _ : ℝ => g0) y) ≤
            ∫ y in Set.Ici x, (Set.Ico 0 B).indicator (fun _ : ℝ => g0) y := by
          rw [← integral_indicator measurableSet_Ici]
          refine integral_mono hci (hci.indicator measurableSet_Ici) (fun y => ?_)
          by_cases h : y ∈ Set.Ici x
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h]
            exact Set.indicator_nonpos (fun _ _ => hg00) _
        linarith
      linarith
    have hGnn := hcert.nonneg
    have hbell : ∀ (τ : ℕ) (l : ℝ), 0 ≤ l →
        bellmanValue fmt D ρL η μ τ l ≤ ((A * τ + (1 / η) * G l : ℝ) : EReal) := fun τ l h =>
      bellman_potential_bound fmt D ρL η μ hρL hη hη1 hμ G A hcert τ l h
    have htot := tot_le_bellman fmt D ρL η μ hρL hη hη1 hμ _ hbell
      (fun τ => A * τ + (1 / η) * (B * (-g0))) (fun τ l h => by
        have := mul_le_mul_of_nonneg_left (hGle l h) (show 0 ≤ 1 / η by positivity)
        linarith)
    -- the bid rule for a fixed seed
    set bid : S → Bids := fun seed t p => π.bid t (seed, p.1, p.2) with hbid
    have hbm : ∀ seed t, Measurable (bid seed t) := fun seed t =>
      (π.measurable_bid t).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    set X : S × (ℕ → ValuePair) → ℝ := fun ω => tot fmt ρL η μ lam₁ (bid ω.1) T ω.2 with hX
    have hbidm : ∀ t, Measurable (fun ω : S × (ℕ → ValuePair) => bidP (bid ω.1) ω.2 t) := by
      intro t
      have h1 : Measurable (fun ω : S × (ℕ → ValuePair) => fun i : Fin t => ω.2 i) :=
        measurable_pi_lambda _ fun i : Fin t => (measurable_pi_apply (i : ℕ)).comp measurable_snd
      have h2 : Measurable (fun ω : S × (ℕ → ValuePair) => (ω.2 t).2) := by
        have h3 : Measurable (fun ω : S × (ℕ → ValuePair) => ω.2 t) :=
          (measurable_pi_apply t).comp measurable_snd
        exact h3.snd
      have h4 : Measurable (fun ω : S × (ℕ → ValuePair) => (ω.1, (fun i : Fin t => ω.2 i), (ω.2 t).2)) :=
        measurable_fst.prodMk (h1.prodMk h2)
      exact (π.measurable_bid t).comp h4
    have hXm : Measurable X :=
      meas_tot fmt ρL η μ (α := S × (ℕ → ValuePair)) (l := fun _ => lam₁) (bid := fun ω => bid ω.1)
        (v := Prod.snd) measurable_const hbidm measurable_snd T
    have hXi : Integrable X (ν.prod (pathLaw D)) :=
      Integrable.of_bound hXm.aestronglyMeasurable _ (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact tot_bound fmt ρL η μ lam₁ hρL hη hη1 hμ hl _ _ T)
    set Bd := A * T + (1 / η) * G lam₁ with hBd
    have hbellr : (bellmanValue fmt D ρL η μ T lam₁).toReal ≤ Bd := by
      have h1 := EReal.toReal_le_toReal (hbell T lam₁ hl)
        (EReal.bot_lt_zero.trans_le (bell_nonneg fmt D ρL η μ T lam₁)).ne' (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at h1
    have hXint : (∫ ω, X ω ∂(ν.prod (pathLaw D))) ≤ Bd := by
      rw [integral_prod _ hXi]
      have h1 : ∀ seed, (∫ v, X (seed, v) ∂(pathLaw D)) ≤ Bd := fun seed =>
        (htot T lam₁ hl (bid seed) (hbm seed)).trans hbellr
      have h2 := integral_mono hXi.integral_prod_left (integrable_const Bd) h1
      simpa using h2
    -- pathwise comparison
    have hpath : ∀ ω : S × (ℕ → ValuePair),
        runValue fmt ρL η lam₁ π T ω.1 ω.2 ≤ X ω + μ * runOptimizerPayment fmt ρL η lam₁ π T ω.1 ω.2 := by
      intro ω
      unfold runValue runOptimizerPayment
      rw [hX]
      unfold tot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have hp := (path_bound fmt ρL η lam₁ hρL hη hη1 hl (bid ω.1) ω.2 t).1
      have h1 := (payO_cap fmt μ _ hp (bidP (bid ω.1) ω.2 t) _ (mul_nonneg hp (ω.2 t).1.2.1)
        (mul_le_of_le_one_right hp (ω.2 t).1.2.2)).2.2
      have h2 := mul_le_mul_of_nonneg_left h1 hμ
      show ((ω.2 t).2 : ℝ) * (if path fmt ρL η lam₁ (bid ω.1) ω.2 t * ((ω.2 t).1 : ℝ) <
          ((bidP (bid ω.1) ω.2 t : ℝ≥0) : ℝ) then 1 else 0) ≤
        rew fmt μ (path fmt ρL η lam₁ (bid ω.1) ω.2 t) (bidP (bid ω.1) ω.2 t) (ω.2 t) +
          μ * auctionPayO fmt (bidP (bid ω.1) ω.2 t)
            (path fmt ρL η lam₁ (bid ω.1) ω.2 t * ((ω.2 t).1 : ℝ))
      unfold rew
      linarith
    have hrv0 : ∀ ω : S × (ℕ → ValuePair), 0 ≤ runValue fmt ρL η lam₁ π T ω.1 ω.2 := by
      intro ω
      refine Finset.sum_nonneg fun t _ => mul_nonneg (ω.2 t).2.2.1 (by split_ifs <;> norm_num)
    have hae : ∀ᵐ ω ∂(ν.prod (pathLaw D)),
        runValue fmt ρL η lam₁ π T ω.1 ω.2 ≤ X ω + μ * ((T : ℝ) * ρO) := by
      filter_upwards [hfeas] with ω hω
      refine (hpath ω).trans ?_
      have := mul_le_mul_of_nonneg_left hω hμ
      linarith
    have hYi : Integrable (fun ω => X ω + μ * ((T : ℝ) * ρO)) (ν.prod (pathLaw D)) :=
      hXi.add (integrable_const _)
    have hYnn : 0 ≤ᵐ[ν.prod (pathLaw D)] fun ω => X ω + μ * ((T : ℝ) * ρO) := by
      filter_upwards [hae] with ω hω
      exact (hrv0 ω).trans hω
    have hE : expectedOptimizerValue fmt D ρL η lam₁ ν π T ≤ ENNReal.ofReal (Bd + μ * ((T : ℝ) * ρO)) := by
      unfold expectedOptimizerValue
      have h1 : (∫⁻ ω, ENNReal.ofReal (runValue fmt ρL η lam₁ π T ω.1 ω.2) ∂(ν.prod (pathLaw D)))
          ≤ ∫⁻ ω, ENNReal.ofReal (X ω + μ * ((T : ℝ) * ρO)) ∂(ν.prod (pathLaw D)) :=
        lintegral_mono_ae (hae.mono fun ω h => ENNReal.ofReal_le_ofReal h)
      refine h1.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hYi hYnn]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add hXi (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    have hBd0 : 0 ≤ Bd + μ * ((T : ℝ) * ρO) := by
      have h1 := integral_nonneg_of_ae hYnn
      rw [integral_add hXi (integrable_const _)] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      linarith
    have hfin := coe_le _ _ hBd0 hE
    refine hfin.trans ?_
    rw [hopt, hr, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    -- arithmetic
    have hη4 : η < 1 / 4 := h4
    have h1η : 0 < 1 - η := by linarith
    have hΛ0 : 0 ≤ Λ := by
      refine div_nonneg ?_ h1η.le
      have : η * ρL ≤ ρL := mul_le_of_le_one_left hρL.le hη1.le
      linarith
    have hΛ2 : Λ ≤ 2 * B := by
      rw [hΛ, div_le_iff₀ h1η]
      have h2 := mul_le_mul_of_nonneg_left hη4.le hB0
      have h3 := mul_nonneg hη.le hρL.le
      nlinarith
    have hηsig : η / sig = sig := by
      rw [div_eq_iff hsig0.ne', ← sq]; exact hsq.symm
    have hAle : A ≤ r + μ * sig + sig * K := by
      have e : A = r + μ * sig + (η / sig) * ((ρL ^ 2 + Λ ^ 2) * (-g0)) := by rw [hA]; ring
      rw [e, hηsig]
      have h2 : Λ ^ 2 ≤ 4 * B ^ 2 := by
        have := pow_le_pow_left₀ hΛ0 hΛ2 2
        nlinarith
      have h3 : (ρL ^ 2 + Λ ^ 2) * (-g0) ≤ K :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left h3 hsig0.le
      linarith
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h5 := mul_le_mul_of_nonneg_right hAle hT0
    have h6 := mul_le_mul_of_nonneg_left (hGle lam₁ hl) (show 0 ≤ 1 / η by positivity)
    have h7 : (μ + K) * ((T : ℝ) * sig) ≤ C * ((T : ℝ) * sig) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (mul_nonneg hT0 hsig0.le)
      linarith
    have h8 : B * (-g0) * (1 / η) ≤ C * (1 / η) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      linarith
    rw [hBd]
    linarith
  obtain ⟨C, hC, h1⟩ := main
  refine ⟨C, hC, h1, ?_⟩
  intro a b ha hb T η lam₁ hT hη hη1 hlo hhi hl hlρ S _ ν _ π hfeas
  refine (h1 T η lam₁ hT hη hη1 hl hlρ S ν π hfeas).trans (add_le_add le_rfl ?_)
  rw [EReal.coe_le_coe_iff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h23 : 0 < (T : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hT0 _
  have hneg : (T : ℝ) ^ (-(2 / 3) : ℝ) = ((T : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := Real.rpow_neg hT0.le _
  have h13 : (T : ℝ) * Real.sqrt ((T : ℝ) ^ (-(2 / 3) : ℝ)) = (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
    conv_lhs => lhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT0]
    norm_num
  have e1 : (T : ℝ) * Real.sqrt η ≤ Real.sqrt b * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    have h2 : Real.sqrt η ≤ Real.sqrt b * Real.sqrt ((T : ℝ) ^ (-(2 / 3) : ℝ)) := by
      rw [← Real.sqrt_mul hb.le]
      exact Real.sqrt_le_sqrt hhi
    have h3 := mul_le_mul_of_nonneg_left h2 hT0.le
    refine h3.trans (le_of_eq ?_)
    rw [← h13]; ring
  have e2 : 1 / η ≤ 1 / a * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hneg] at hlo
    have h2 : 0 < a * ((T : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := mul_pos ha (inv_pos.2 h23)
    have h3 := one_div_le_one_div_of_le h2 hlo
    refine h3.trans (le_of_eq ?_)
    field_simp
  rw [add_mul]
  exact add_le_add e1 e2

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_pacing_non_manipulability := @BudgetedAuctionLearning.Robustness.chk_pacing_non_manipulability
