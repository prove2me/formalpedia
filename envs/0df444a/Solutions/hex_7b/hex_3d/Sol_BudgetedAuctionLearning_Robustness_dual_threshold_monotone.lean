-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.dual_threshold_monotone
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:37:32.921749+00:00
-- url     : https://prove2.me/submissions/7b6d2158-0859-40a0-8c86-88342f5011f3

import Mathlib
import Definitions.hex_8f.hex_33.Def_BudgetedAuctionLearning_Robustness_DualPotential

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

lemma duality {ι : Type*} (x y : ι → ℝ) (c : ℝ)
    (hmix : ∀ i j (t : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ t * y i + (1 - t) * y j → t * x i + (1 - t) * x j ≤ c)
    (hslater : ∃ i, 0 < y i) : ∃ h : ℝ, 0 ≤ h ∧ ∀ i, x i + h * y i ≤ c := by
  have h1 : ∀ i, 0 ≤ y i → x i ≤ c := fun i hi => by
    have := hmix i i 1 zero_le_one le_rfl (by simpa using hi)
    simpa using this
  have h2 : ∀ i j, 0 < y i → y j < 0 → (x j - c) / (-y j) ≤ (c - x i) / y i := by
    intro i j hi hj
    have hd : 0 < y i - y j := by linarith
    have ht0 : 0 ≤ -y j / (y i - y j) := div_nonneg (by linarith) hd.le
    have ht1 : -y j / (y i - y j) ≤ 1 := by rw [div_le_one hd]; linarith
    have h1t : 1 - -y j / (y i - y j) = y i / (y i - y j) := by field_simp; ring
    have := hmix i j _ ht0 ht1 (by
      rw [h1t]
      have : -y j / (y i - y j) * y i + y i / (y i - y j) * y j = 0 := by ring
      rw [this])
    rw [h1t, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd] at this
    rw [div_le_div_iff₀ (by linarith) hi]
    nlinarith
  obtain ⟨i0, hi0⟩ := hslater
  let S : Set ℝ := insert 0 {z | ∃ j, y j < 0 ∧ z = (x j - c) / (-y j)}
  have hSb : ∀ i, 0 < y i → ∀ z ∈ S, z ≤ (c - x i) / y i := by
    intro i hi z hz
    rcases hz with rfl | ⟨j, hj, rfl⟩
    · exact div_nonneg (by linarith [h1 i hi.le]) hi.le
    · exact h2 i j hi hj
  have hSbdd : BddAbove S := ⟨_, hSb i0 hi0⟩
  have hSne : S.Nonempty := ⟨0, Set.mem_insert _ _⟩
  refine ⟨sSup S, le_csSup hSbdd (Set.mem_insert _ _), fun i => ?_⟩
  rcases lt_trichotomy (y i) 0 with hi | hi | hi
  · have := le_csSup hSbdd (Set.mem_insert_of_mem 0 (s := {z | ∃ j, y j < 0 ∧ z = (x j - c) / (-y j)})
      ⟨i, hi, rfl⟩)
    rw [div_le_iff₀ (by linarith)] at this
    nlinarith
  · rw [hi]; simpa using h1 i hi.ge
  · have := csSup_le hSne (hSb i hi)
    rw [le_div_iff₀ hi] at this
    linarith

/-! The small constant bid. -/

noncomputable def cst (b : ℝ≥0) : FakeValue := ⟨fun _ => b, measurable_const⟩

lemma bdd_cst (b : ℝ≥0) (M : ℝ) (h : (b : ℝ) ≤ M) : Bdd M (cst b) := fun _ => h

end Dev.C
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Mono
open Dev.C

variable (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D] (ρL μ : ℝ)

end Dev.Mono

open Dev.C Dev.Mono in
theorem chk_dual_threshold_monotone (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) :
    MonotoneOn (dualThreshold fmt D ρL μ) (Set.Ici 0) := by
  intro l1 hl1 l2 hl2 h12
  have hl10 : (0 : ℝ) ≤ l1 := hl1
  have hl20 : (0 : ℝ) ≤ l2 := hl2
  rcases h12.eq_or_lt with h | h12
  · rw [h]
  have hl2pos : 0 < l2 := lt_of_le_of_lt hl10 h12
  have hm1 : 0 ≤ μ * l1 := mul_nonneg hμ hl10
  have hm2 : 0 ≤ μ * l2 := mul_nonneg hμ hl20
  have h2M : (1 : ℝ) < 2 := one_lt_two
  have hbench := bench_le D fmt ρL μ
  unfold dualThreshold
  generalize hR : lagrangianBenchmark fmt D ρL μ = R at hbench ⊢
  induction R using EReal.rec with
  | top => exact absurd hbench (not_le.mpr (EReal.coe_lt_top _))
  | bot =>
    refine iSup_le fun g => iSup_le fun hg => ?_
    exfalso
    have h := (dual_le D fmt ρL μ l1 g hm1 h2M ⊥).1 hg.2 (cst 0) (bdd_cst 0 2 (by simp))
    exact absurd h (not_le.mpr (EReal.bot_lt_coe _))
  | coe r =>
    set S1 : Set ℝ := {g | g ≤ 0 ∧ dualFunction fmt D ρL μ l1 g ≤ (r : EReal)} with hS1
    rcases S1.eq_empty_or_nonempty with he | hne
    · refine iSup_le fun g => iSup_le fun hg => ?_
      have : g ∈ S1 := hg
      rw [he] at this
      exact absurd this (Set.notMem_empty _)
    have hbdd : BddAbove S1 := ⟨0, fun g hg => hg.1⟩
    set g1 := sSup S1 with hg1
    have hg10 : g1 ≤ 0 := csSup_le hne fun g hg => hg.1
    -- the supremum is attained at `l1`
    have hatt : ∀ a, Bdd 2 a → obj fmt D ρL μ l1 g1 a ≤ r := by
      intro a ha
      have hcl : IsClosed {g : ℝ | obj fmt D ρL μ l1 g a ≤ r} := by
        unfold obj
        exact isClosed_le (by fun_prop) continuous_const
      have hsub : S1 ⊆ {g : ℝ | obj fmt D ρL μ l1 g a ≤ r} := by
        intro g hg
        have := (dual_le D fmt ρL μ l1 g hm1 h2M r).1 hg.2 a ha
        exact_mod_cast this
      exact closure_minimal hsub hcl (csSup_mem_closure hne hbdd)
    have hle1 : (⨆ (g : ℝ) (_ : g ≤ 0 ∧ dualFunction fmt D ρL μ l1 g ≤ (r : EReal)), (g : EReal))
        ≤ (g1 : EReal) :=
      iSup_le fun g => iSup_le fun hg => EReal.coe_le_coe_iff.2 (le_csSup hbdd hg)
    refine hle1.trans ?_
    have fin : ∀ g, g1 ≤ g → g ≤ 0 → (∀ a, Bdd 2 a → obj fmt D ρL μ l2 g a ≤ r) →
        (g1 : EReal) ≤ ⨆ (g : ℝ) (_ : g ≤ 0 ∧ dualFunction fmt D ρL μ l2 g ≤ (r : EReal)), (g : EReal) := by
      intro g hge hg0 hall
      refine le_iSup_of_le g (le_iSup_of_le ⟨hg0, ?_⟩ (EReal.coe_le_coe_iff.2 hge))
      exact (dual_le D fmt ρL μ l2 g hm2 h2M r).2 fun a ha => EReal.coe_le_coe_iff.2 (hall a ha)
    by_cases hall : ∀ a, Bdd 2 a → obj fmt D ρL μ l2 g1 a ≤ r
    · exact fin g1 le_rfl hg10 hall
    push Not at hall
    obtain ⟨a, ha, hlt⟩ := hall
    have h1 := hatt a ha
    have hQ := Q_nonneg D fmt a
    have hPn := P_nonneg D fmt a
    -- sign of the slope in `λ`
    have hslope : μ * Q fmt D a + g1 * P fmt D a < 0 := by
      have e : obj fmt D ρL μ l2 g1 a - obj fmt D ρL μ l1 g1 a =
          -(l2 - l1) * (μ * Q fmt D a + g1 * P fmt D a) := by unfold obj; ring
      by_contra hc
      push Not at hc
      have : 0 ≤ (l2 - l1) * (μ * Q fmt D a + g1 * P fmt D a) := mul_nonneg (by linarith) hc
      linarith
    have hP : 0 < P fmt D a := by
      rcases hPn.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero, add_zero] at hslope
        exact absurd hslope (not_lt.mpr (mul_nonneg hμ hQ))
    rcases lt_trichotomy (l2 * P fmt D a) ρL with hy | hy | hy
    · exfalso
      set l3 := ρL / P fmt D a with hl3
      have hl3P : l3 * P fmt D a = ρL := div_mul_cancel₀ _ hP.ne'
      have h23 : l2 < l3 := by rw [hl3, lt_div_iff₀ hP]; exact hy
      have hl30 : 0 ≤ l3 := by linarith
      have hf := le_bench_det D fmt ρL μ hμ a (M := 2) one_le_two ha l3 hl30 hl3P.ge
      rw [hR] at hf
      have hf' : U D a - μ * l3 * Q fmt D a ≤ r := by exact_mod_cast hf
      have e : obj fmt D ρL μ l3 g1 a - obj fmt D ρL μ l2 g1 a =
          -(l3 - l2) * (μ * Q fmt D a + g1 * P fmt D a) := by unfold obj; ring
      have e2 : obj fmt D ρL μ l3 g1 a = U D a - μ * l3 * Q fmt D a := by
        unfold obj; rw [hl3P]; ring
      have : (l3 - l2) * (μ * Q fmt D a + g1 * P fmt D a) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hslope
      linarith
    · exfalso
      have hf := le_bench_det D fmt ρL μ hμ a (M := 2) one_le_two ha l2 hl20 hy.ge
      rw [hR] at hf
      have hf' : U D a - μ * l2 * Q fmt D a ≤ r := by exact_mod_cast hf
      have e2 : obj fmt D ρL μ l2 g1 a = U D a - μ * l2 * Q fmt D a := by
        unfold obj; rw [hy]; ring
      linarith
    · -- Slater point: apply duality
      obtain ⟨h, hh, hdual⟩ := duality (ι := {a : FakeValue // Bdd 2 a})
        (fun b => U D b.1 - μ * l2 * Q fmt D b.1) (fun b => l2 * P fmt D b.1 - ρL) r
        (by
          intro i j t ht0 ht1 hy0
          have := le_bench_mix D fmt ρL μ hμ t ht0 ht1 i.1 j.1 (M := 2) one_le_two i.2 j.2 l2 hl20
            (by nlinarith)
          rw [hR] at this
          exact_mod_cast this)
        ⟨⟨a, ha⟩, by simpa using hy⟩
      have hobj : ∀ b : FakeValue, obj fmt D ρL μ l2 (-h) b =
          (U D b - μ * l2 * Q fmt D b) + h * (l2 * P fmt D b - ρL) := by
        intro b; unfold obj; ring
      have hall2 : ∀ b, Bdd 2 b → obj fmt D ρL μ l2 (-h) b ≤ r := fun b hb => by
        rw [hobj]; exact hdual ⟨b, hb⟩
      rcases le_or_gt g1 (-h) with hc | hc
      · exact fin (-h) hc (by linarith) hall2
      · exfalso
        have h3 := hall2 a ha
        have e : obj fmt D ρL μ l2 (-h) a - obj fmt D ρL μ l2 g1 a =
            (g1 - -h) * (l2 * P fmt D a - ρL) := by unfold obj; ring
        have : 0 ≤ (g1 - -h) * (l2 * P fmt D a - ρL) := mul_nonneg (by linarith) (by linarith)
        linarith

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_dual_threshold_monotone := @BudgetedAuctionLearning.Robustness.chk_dual_threshold_monotone
