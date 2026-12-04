-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.dual_threshold_eventually_zero
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:37:32.924649+00:00
-- url     : https://prove2.me/submissions/ae2d582d-83cb-47cf-b562-a80104d80317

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

lemma U_le (a : FakeValue) : U D a ≤ meanOptimizerValue D :=
  integral_mono (int_U D a) (int_vO D) (fun v => roundValue_le _ _)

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

lemma U_cst_ge (δ : ℝ≥0) (hδ : (0 : ℝ) < δ) : zeroLearnerValueMass D ≤ U D (cst δ) := by
  unfold zeroLearnerValueMass U
  refine integral_mono ?_ (int_U D _) (fun v => ?_)
  · refine int_bdd D (M := 1) (meas_vO.mul (Measurable.ite ?_ measurable_const measurable_const))
      (fun v => mul_nonneg v.2.2.1 (by split_ifs <;> norm_num)) (fun v => ?_)
    · exact meas_vL (measurableSet_singleton 0)
    · have := v.2.2.2
      split_ifs <;> simp <;> linarith
  · unfold roundValue
    by_cases h : (v.1 : ℝ) = 0
    · have : (v.1 : ℝ) < ((cst δ).toFun v.2 : ℝ) := by rw [h]; exact hδ
      rw [if_pos h, if_pos this]
    · rw [if_neg h, mul_zero]
      exact mul_nonneg v.2.2.1 (by split_ifs <;> norm_num)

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
namespace Dev.Event
open Dev.C

variable (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]

lemma meas_pos (k : ℝ) : Measurable (fun v : ValuePair => max ((v.2 : ℝ) - k * (v.1 : ℝ)) 0) :=
  (meas_vO.sub (meas_vL.const_mul k)).max measurable_const

lemma int_pos (k : ℝ) (hk : 0 ≤ k) :
    Integrable (fun v : ValuePair => max ((v.2 : ℝ) - k * (v.1 : ℝ)) 0) D := by
  refine int_bdd D (M := 1) (meas_pos k) (fun v => le_max_right _ _) (fun v => ?_)
  refine max_le ?_ zero_le_one
  have : 0 ≤ k * (v.1 : ℝ) := mul_nonneg hk v.1.2.1
  have := v.2.2.2
  linarith

/-- `U - kQ` is at most `E (v_O - k v_L)^+` for either auction format. -/
lemma U_sub_le (k : ℝ) (hk : 0 ≤ k) {a : FakeValue} {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) :
    U D a - k * Q fmt D a ≤ ∫ v : ValuePair, max ((v.2 : ℝ) - k * (v.1 : ℝ)) 0 ∂D := by
  have e : U D a - k * Q fmt D a =
      ∫ v, (roundValue (a.toFun v.2) v - k * roundPayO fmt (a.toFun v.2) v) ∂D := by
    rw [integral_sub (int_U D a) ((int_Q D fmt hM ha).const_mul k), integral_const_mul]; rfl
  rw [e]
  refine integral_mono ((int_U D a).sub ((int_Q D fmt hM ha).const_mul k)) (int_pos D k hk) (fun v => ?_)
  show roundValue (a.toFun v.2) v - k * roundPayO fmt (a.toFun v.2) v ≤ _
  by_cases h : (v.1 : ℝ) < (a.toFun v.2 : ℝ)
  · have h1 : roundValue (a.toFun v.2) v = (v.2 : ℝ) := by simp [roundValue, h]
    have h2 : (v.1 : ℝ) ≤ roundPayO fmt (a.toFun v.2) v := by
      unfold roundPayO auctionPayO
      rw [if_pos h]
      cases fmt
      · exact h.le
      · exact le_rfl
    have := mul_le_mul_of_nonneg_left h2 hk
    refine le_trans ?_ (le_max_left _ _)
    rw [h1]; linarith
  · have h1 : roundValue (a.toFun v.2) v = 0 := by simp [roundValue, h]
    have := mul_nonneg hk (roundPayO_nonneg fmt (a.toFun v.2) v)
    refine le_trans ?_ (le_max_right _ _)
    rw [h1]; linarith

lemma zero_le_bench (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) (r : ℝ)
    (hr : lagrangianBenchmark fmt D ρL μ = (r : EReal)) : zeroLearnerValueMass D ≤ r := by
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  obtain ⟨δ, hδ, hδ1, hP, hcost⟩ := small_bid D fmt ρL hρL hEL (τ / (μ + 1)) (by positivity)
  have h := le_bench_det D fmt ρL μ hμ (cst δ) (M := 1) le_rfl (bdd_cst _ _ hδ1)
    (ρL / P fmt D (cst δ)) (div_nonneg hρL.le hP.le) (by rw [div_mul_cancel₀ _ hP.ne'])
  rw [hr, EReal.coe_le_coe_iff] at h
  have hU := U_cst_ge D δ hδ
  have hQ := Q_nonneg D fmt (cst δ)
  have hc0 : 0 ≤ ρL / P fmt D (cst δ) * Q fmt D (cst δ) := mul_nonneg (div_nonneg hρL.le hP.le) hQ
  have h1 : μ * (ρL / P fmt D (cst δ) * Q fmt D (cst δ)) ≤ τ := by
    have h2 : μ * (ρL / P fmt D (cst δ) * Q fmt D (cst δ)) ≤ μ * (τ / (μ + 1)) :=
      mul_le_mul_of_nonneg_left hcost.le hμ
    have h3 : μ * (τ / (μ + 1)) ≤ τ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    exact h2.trans h3
  rw [mul_assoc] at h
  linarith

/-- With `μ = 0` the benchmark reaches the optimizer's whole mean value. -/
lemma meanO_le_bench (ρL : ℝ) (hρL : 0 < ρL) (hEL : 0 < meanLearnerValue D) (r : ℝ)
    (hr : lagrangianBenchmark fmt D ρL 0 = (r : EReal)) : meanOptimizerValue D ≤ r := by
  obtain ⟨δ, hδ, hδ1, hP, -⟩ := small_bid D fmt ρL hρL hEL 1 one_pos
  have hbig : U D (cst 2) = meanOptimizerValue D := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have : (v.1 : ℝ) < ((cst 2).toFun v.2 : ℝ) := by
      show (v.1 : ℝ) < ((2 : ℝ≥0) : ℝ)
      have := v.1.2.2
      norm_num; linarith
    show roundValue ((cst 2).toFun v.2) v = (v.2 : ℝ)
    unfold roundValue
    rw [if_pos this, mul_one]
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) * meanOptimizerValue D ≤ r := by
    intro t ht ht1
    have htP : 0 < t * P fmt D (cst δ) := mul_pos ht hP
    have h := le_bench_mix D fmt ρL 0 le_rfl t ht.le ht1 (cst δ) (cst 2) (M := 2) one_le_two
      (bdd_cst _ _ (hδ1.trans one_le_two)) (bdd_cst _ _ (by norm_num))
      (ρL / (t * P fmt D (cst δ))) (div_nonneg hρL.le htP.le) (by
        have h1 : 0 ≤ (1 - t) * P fmt D (cst 2) := mul_nonneg (by linarith) (P_nonneg D fmt _)
        have h2 : ρL / (t * P fmt D (cst δ)) * (t * P fmt D (cst δ)) = ρL := div_mul_cancel₀ _ htP.ne'
        rw [mul_add]
        have := mul_nonneg (div_nonneg hρL.le htP.le) h1
        linarith)
    rw [hr, EReal.coe_le_coe_iff] at h
    simp only [zero_mul, sub_zero] at h
    rw [hbig] at h
    have := mul_nonneg ht.le (U_nonneg D (cst δ))
    linarith
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  have hE := meanO_nonneg D
  have ht : 0 < min 1 (τ / (meanOptimizerValue D + 1)) := lt_min one_pos (by positivity)
  have := key _ ht (min_le_left _ _)
  have h2 : min 1 (τ / (meanOptimizerValue D + 1)) * meanOptimizerValue D ≤ τ := by
    have h3 := mul_le_mul_of_nonneg_right (min_le_right 1 (τ / (meanOptimizerValue D + 1))) hE
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma tendsto_pos (μ : ℝ) (hμ : 0 < μ) :
    Tendsto (fun n : ℕ => ∫ v : ValuePair, max ((v.2 : ℝ) - μ * n * (v.1 : ℝ)) 0 ∂D) atTop
      (𝓝 (zeroLearnerValueMass D)) := by
  unfold zeroLearnerValueMass
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (meas_pos _).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
  · refine Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ zero_le_one
    have : 0 ≤ μ * n * (v.1 : ℝ) := mul_nonneg (mul_nonneg hμ.le (Nat.cast_nonneg n)) v.1.2.1
    have := v.2.2.2
    linarith
  · refine Eventually.of_forall fun v => ?_
    by_cases h : (v.1 : ℝ) = 0
    · rw [if_pos h, mul_one]
      have : ∀ n : ℕ, max ((v.2 : ℝ) - μ * n * (v.1 : ℝ)) 0 = (v.2 : ℝ) := by
        intro n
        rw [h, mul_zero, sub_zero, max_eq_left v.2.2.1]
      simp only [this]
      exact tendsto_const_nhds
    · rw [if_neg h, mul_zero]
      have hpos : 0 < (v.1 : ℝ) := lt_of_le_of_ne v.1.2.1 (Ne.symm h)
      have : ∀ᶠ n : ℕ in atTop, max ((v.2 : ℝ) - μ * n * (v.1 : ℝ)) 0 = 0 := by
        have ht : Tendsto (fun n : ℕ => μ * n * (v.1 : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop hμ).atTop_mul_const hpos
        filter_upwards [ht.eventually_ge_atTop 1] with n hn
        refine max_eq_right ?_
        have := v.2.2.2
        linarith
      exact tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm)

end Dev.Event

open Dev.C Dev.Event in
theorem chk_dual_threshold_eventually_zero (fmt : AuctionFormat) (D : Measure ValuePair)
    [IsProbabilityMeasure D] (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D)
    (hcase : (∃ ε : ℝ, 0 < ε ∧ ValueGap D ε) ∨
      ((zeroLearnerValueMass D : ℝ) : EReal) < lagrangianBenchmark fmt D ρL μ) :
    ∃ lamBar : ℝ, 0 ≤ lamBar ∧ dualThreshold fmt D ρL μ lamBar = 0 := by
  obtain ⟨r, hr⟩ := bench_real D fmt ρL μ hρL hμ hEL
  have fin : ∀ lam : ℝ, 0 ≤ lam → (∀ a, Bdd 2 a → U D a - μ * lam * Q fmt D a ≤ r) →
      dualThreshold fmt D ρL μ lam = 0 := by
    intro lam hl h
    have hf : dualFunction fmt D ρL μ lam 0 ≤ lagrangianBenchmark fmt D ρL μ := by
      rw [hr]
      refine (dual_le D fmt ρL μ lam 0 (mul_nonneg hμ hl) one_lt_two _).2 fun a ha => ?_
      rw [EReal.coe_le_coe_iff]
      unfold obj
      rw [zero_mul, add_zero]
      exact h a ha
    unfold dualThreshold
    refine le_antisymm (iSup_le fun g => iSup_le fun hg => ?_) ?_
    · exact_mod_cast hg.1
    · exact le_iSup_of_le 0 (le_iSup_of_le ⟨le_rfl, hf⟩ (by simp))
  have main : ∀ lam : ℝ, 0 ≤ lam →
      (∫ v : ValuePair, max ((v.2 : ℝ) - μ * lam * (v.1 : ℝ)) 0 ∂D) ≤ r →
      dualThreshold fmt D ρL μ lam = 0 := fun lam hl h =>
    fin lam hl fun a ha => (U_sub_le fmt D _ (mul_nonneg hμ hl) one_le_two ha).trans h
  rcases hμ.eq_or_lt with hμ0 | hμpos
  · refine ⟨0, le_rfl, fin 0 le_rfl fun a _ => ?_⟩
    rw [mul_zero, zero_mul, sub_zero]
    refine (U_le D a).trans ?_
    exact meanO_le_bench fmt D ρL hρL hEL r (by rw [hμ0]; exact hr)
  rcases hcase with ⟨ε, hε, hgap⟩ | hlt
  · have hz := zero_le_bench fmt D ρL μ hρL hμ hEL r hr
    have hl : 0 ≤ 1 / (μ * ε) := by positivity
    refine ⟨1 / (μ * ε), hl, main _ hl (le_trans ?_ hz)⟩
    have hk : μ * (1 / (μ * ε)) = 1 / ε := by field_simp
    rw [hk]
    unfold zeroLearnerValueMass
    refine integral_mono_ae (int_pos D _ (by positivity)) ?_ ?_
    · refine int_bdd D (M := 1) (meas_vO.mul (Measurable.ite (meas_vL (measurableSet_singleton 0))
        measurable_const measurable_const))
        (fun v => mul_nonneg v.2.2.1 (by split_ifs <;> norm_num)) (fun v => ?_)
      have := v.2.2.2
      split_ifs <;> simp <;> linarith
    · have hae : ∀ᵐ v ∂D, ¬ (0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < (v.2 : ℝ) * ε) := by
        rw [ae_iff]
        simp only [not_not]
        exact hgap
      filter_upwards [hae] with v hv
      by_cases h : (v.1 : ℝ) = 0
      · rw [if_pos h, h, mul_zero, sub_zero, mul_one, max_eq_left v.2.2.1]
      · rw [if_neg h, mul_zero]
        have hpos : 0 < (v.1 : ℝ) := lt_of_le_of_ne v.1.2.1 (Ne.symm h)
        have h2 : (v.2 : ℝ) * ε ≤ (v.1 : ℝ) := not_lt.1 fun h' => hv ⟨hpos, h'⟩
        refine max_le ?_ le_rfl
        have : (v.2 : ℝ) ≤ 1 / ε * (v.1 : ℝ) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hε]; exact h2
        linarith
  · rw [hr, EReal.coe_lt_coe_iff] at hlt
    obtain ⟨n, hn⟩ := ((tendsto_pos D μ hμpos).eventually (gt_mem_nhds hlt)).exists
    exact ⟨n, Nat.cast_nonneg n, main _ (Nat.cast_nonneg n) hn.le⟩

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_dual_threshold_eventually_zero := @BudgetedAuctionLearning.Robustness.chk_dual_threshold_eventually_zero
