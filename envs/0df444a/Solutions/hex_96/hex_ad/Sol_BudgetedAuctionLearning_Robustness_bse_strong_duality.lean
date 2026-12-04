-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.bse_strong_duality
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:37:32.948811+00:00
-- url     : https://prove2.me/submissions/084abe3d-bd88-482c-b903-2a1c665aef3f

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

omit [IsProbabilityMeasure D] in
lemma meanO_nonneg : 0 ≤ meanOptimizerValue D := integral_nonneg fun v => v.2.2.1

/-! Truncation of fake values. -/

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

/-! The dual function. -/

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

lemma randValue_ne_top (V : RandomizedFakeValue) : randValue D V ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (randValue_le D V)

lemma randValue_toReal_le (V : RandomizedFakeValue) : (randValue D V).toReal ≤ meanOptimizerValue D := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (randValue_le D V)
  rwa [ENNReal.toReal_ofReal (meanO_nonneg D)] at this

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

end Dev.C
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Strong
open Dev.C

variable (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]

noncomputable def trV (V : RandomizedFakeValue) : RandomizedFakeValue :=
  have := V.isMarkov
  ⟨V.kernel.map (fun b => min b 2), Kernel.IsMarkovKernel.map _ (measurable_id.min measurable_const)⟩

lemma lint_trV (V : RandomizedFakeValue) (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) (x : I) :
    ∫⁻ b, f b ∂((trV V).kernel x) = ∫⁻ b, f (min b 2) ∂(V.kernel x) := by
  have hm : Measurable (fun b : ℝ≥0 => min b 2) := measurable_id.min measurable_const
  show ∫⁻ b, f b ∂((V.kernel.map (fun b => min b 2)) x) = _
  rw [Kernel.map_apply _ hm, lintegral_map hf hm]

lemma two_gt : (1 : ℝ) < ((2 : ℝ≥0) : ℝ) := by norm_num

omit [IsProbabilityMeasure D] in
lemma trV_value (V : RandomizedFakeValue) : randValue D (trV V) = randValue D V := by
  unfold randValue
  refine lintegral_congr fun v => ?_
  rw [lint_trV V _ (meas_ofReal_value v)]
  exact lintegral_congr fun b => congrArg _ (roundValue_min two_gt v)

omit [IsProbabilityMeasure D] in
lemma trV_payL (V : RandomizedFakeValue) : randPayL fmt D (trV V) = randPayL fmt D V := by
  unfold randPayL
  refine lintegral_congr fun v => ?_
  rw [lint_trV V _ (meas_ofReal_payL fmt v)]
  exact lintegral_congr fun b => congrArg _ (roundPayL_min fmt two_gt v)

omit [IsProbabilityMeasure D] in
lemma trV_payO_le (V : RandomizedFakeValue) : randPayO fmt D (trV V) ≤ randPayO fmt D V := by
  unfold randPayO
  refine lintegral_mono fun v => ?_
  rw [lint_trV V _ (meas_ofReal_payO fmt v)]
  exact lintegral_mono fun b => ENNReal.ofReal_le_ofReal (roundPayO_min_le fmt two_gt v)

lemma trV_payO_ne_top (V : RandomizedFakeValue) : randPayO fmt D (trV V) ≠ ⊤ := by
  have h : randPayO fmt D (trV V) ≤ ∫⁻ _, 2 ∂D := by
    unfold randPayO
    refine lintegral_mono fun v => ?_
    have := V.isMarkov
    rw [lint_trV V _ (meas_ofReal_payO fmt v)]
    calc ∫⁻ b, ENNReal.ofReal (roundPayO fmt (min b 2) v) ∂(V.kernel v.2)
        ≤ ∫⁻ _, 2 ∂(V.kernel v.2) := by
          refine lintegral_mono fun b => ?_
          have : roundPayO fmt (min b 2) v ≤ 2 :=
            roundPayO_le fmt _ _ one_le_two (by exact_mod_cast min_le_right b 2)
          simpa using ENNReal.ofReal_le_ofReal this
      _ = 2 := by simp
  exact ne_top_of_le_ne_top (by simp) h

end Dev.Strong

open Dev.C Dev.Strong in
theorem chk_bse_strong_duality (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL ρO : ℝ) (hρL : 0 < ρL) (hρO : 0 < ρO) (hEL : 0 < meanLearnerValue D)
    (hEO : 0 < meanOptimizerValue D) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      bseValue fmt D ρL ρO = lagrangianBenchmark fmt D ρL μ + ((μ * ρO : ℝ) : EReal) ∧
      ∀ μ' : ℝ, 0 ≤ μ' →
        lagrangianBenchmark fmt D ρL μ + ((μ * ρO : ℝ) : EReal) ≤
          lagrangianBenchmark fmt D ρL μ' + ((μ' * ρO : ℝ) : EReal) := by
  -- value and normalized payment of a randomized fake value
  set x : RandomizedFakeValue → ℝ := fun V => (randValue D V).toReal with hx
  set c : RandomizedFakeValue → ℝ := fun V => (randPayO fmt D V).toReal with hc
  have hxv : ∀ V, randValue D V = ENNReal.ofReal (x V) := fun V =>
    (ENNReal.ofReal_toReal (randValue_ne_top D V)).symm
  have hx0 : ∀ V, 0 ≤ x V := fun V => ENNReal.toReal_nonneg
  have hc0 : ∀ V, 0 ≤ c V := fun V => ENNReal.toReal_nonneg
  have hcv : ∀ V, randPayO fmt D V ≠ ⊤ → randPayO fmt D V = ENNReal.ofReal (c V) := fun V h =>
    (ENNReal.ofReal_toReal h).symm
  -- an admissible point of (4)
  have hval : ∀ q V₁ V₂, 0 ≤ q → q ≤ 1 →
      ((ENNReal.ofReal q * randValue D V₁ + ENNReal.ofReal (1 - q) * randValue D V₂ : ℝ≥0∞) : EReal)
        = ((q * x V₁ + (1 - q) * x V₂ : ℝ) : EReal) := by
    intro q V₁ V₂ hq0 hq1
    have h1q : 0 ≤ 1 - q := by linarith
    rw [hxv V₁, hxv V₂, ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul h1q,
      ← ENNReal.ofReal_add (mul_nonneg hq0 (hx0 _)) (mul_nonneg h1q (hx0 _)),
      EReal.coe_ennreal_ofReal,
      max_eq_left (add_nonneg (mul_nonneg hq0 (hx0 _)) (mul_nonneg h1q (hx0 _)))]
  have hOPT_le : bseValue fmt D ρL ρO ≤ ((meanOptimizerValue D : ℝ) : EReal) := by
    unfold bseValue
    refine iSup_le fun q => iSup_le fun V₁ => iSup_le fun V₂ => iSup_le fun l1 => iSup_le fun l2 =>
      iSup_le fun h => ?_
    rw [hval q V₁ V₂ h.1 h.2.1, EReal.coe_le_coe_iff]
    have e1 := mul_le_mul_of_nonneg_left (randValue_toReal_le D V₁) h.1
    have e2 := mul_le_mul_of_nonneg_left (randValue_toReal_le D V₂) (show 0 ≤ 1 - q by linarith [h.2.1])
    change q * x V₁ ≤ _ at e1
    change (1 - q) * x V₂ ≤ _ at e2
    linarith
  have hle_OPT : ∀ q V₁ V₂ l1 l2, BSEFeasible fmt D ρL ρO q V₁ V₂ l1 l2 →
      ((q * x V₁ + (1 - q) * x V₂ : ℝ) : EReal) ≤ bseValue fmt D ρL ρO := by
    intro q V₁ V₂ l1 l2 h
    rw [← hval q V₁ V₂ h.1 h.2.1]
    exact le_iSup_of_le q (le_iSup_of_le V₁ (le_iSup_of_le V₂ (le_iSup_of_le l1 (le_iSup_of_le l2
      (le_iSup_of_le h le_rfl)))))
  -- Slater point
  obtain ⟨δ, hδ, hδ1, hP, hcost⟩ := small_bid D fmt ρL hρL hEL ρO hρO
  set ld := ρL / P fmt D (cst δ) with hld
  have hld0 : 0 ≤ ld := div_nonneg hρL.le hP.le
  set V0 := mixV 1 zero_le_one le_rfl (cst δ) (cst δ) with hV0
  have hb : Bdd 1 (cst δ) := bdd_cst _ _ hδ1
  obtain ⟨hv1, hv2, hv3⟩ := rand_mix D fmt 1 zero_le_one le_rfl (cst δ) (cst δ) le_rfl hb hb
  simp only [one_mul, sub_self, zero_mul, add_zero] at hv1 hv2 hv3
  have hL0 : ENNReal.ofReal ρL ≤ ENNReal.ofReal ld * randPayL fmt D V0 := by
    rw [hV0, hv3, ← ENNReal.ofReal_mul hld0, hld, div_mul_cancel₀ _ hP.ne']
  have hcV0 : c V0 = Q fmt D (cst δ) := by
    simp only [hc, hV0, hv2, ENNReal.toReal_ofReal (Q_nonneg D fmt _)]
  have hV0top : randPayO fmt D V0 ≠ ⊤ := by rw [hV0, hv2]; exact ENNReal.ofReal_ne_top
  -- the G-points
  let G := {p : RandomizedFakeValue × ℝ //
    0 ≤ p.2 ∧ ENNReal.ofReal ρL ≤ ENNReal.ofReal p.2 * randPayL fmt D p.1 ∧ randPayO fmt D p.1 ≠ ⊤}
  have hfeas : ∀ (q : ℝ) (i j : G), 0 ≤ q → q ≤ 1 →
      q * (i.1.2 * c i.1.1) + (1 - q) * (j.1.2 * c j.1.1) ≤ ρO →
      BSEFeasible fmt D ρL ρO q i.1.1 j.1.1 i.1.2 j.1.2 := by
    intro q i j hq0 hq1 hbud
    have h1q : 0 ≤ 1 - q := by linarith
    refine ⟨hq0, hq1, i.2.1, j.2.1, ?_, i.2.2.1, j.2.2.1⟩
    rw [hcv _ i.2.2.2, hcv _ j.2.2.2, ← ENNReal.ofReal_mul (mul_nonneg hq0 i.2.1),
      ← ENNReal.ofReal_mul (mul_nonneg h1q j.2.1),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hq0 i.2.1) (hc0 _))
        (mul_nonneg (mul_nonneg h1q j.2.1) (hc0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [mul_assoc] using hbud
  let i0 : G := ⟨(V0, ld), hld0, hL0, hV0top⟩
  have hslater : 0 < ρO - i0.1.2 * c i0.1.1 := by
    show 0 < ρO - ld * c V0
    rw [hcV0]; linarith
  -- OPT is real
  have hOPT_ge : ((x V0 : ℝ) : EReal) ≤ bseValue fmt D ρL ρO := by
    have := hle_OPT 1 V0 V0 ld ld (hfeas 1 i0 i0 zero_le_one le_rfl (by
      show 1 * (ld * c V0) + (1 - 1) * (ld * c V0) ≤ ρO
      have : 0 < ρO - ld * c V0 := hslater
      linarith))
    simpa using this
  obtain ⟨M, hM⟩ : ∃ M : ℝ, bseValue fmt D ρL ρO = (M : EReal) := by
    refine ⟨(bseValue fmt D ρL ρO).toReal, (EReal.coe_toReal ?_ ?_).symm⟩
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hOPT_le
    · intro hb'
      rw [hb'] at hOPT_ge
      exact absurd hOPT_ge (not_le.mpr (EReal.bot_lt_coe _))
  obtain ⟨h, hh, hdual⟩ := Dev.C.duality (ι := G) (fun i => x i.1.1) (fun i => ρO - i.1.2 * c i.1.1) M
    (by
      intro i j t ht0 ht1 hy
      have := hle_OPT t i.1.1 j.1.1 i.1.2 j.1.2 (hfeas t i j ht0 ht1 (by linarith))
      rw [hM] at this
      exact_mod_cast this)
    ⟨i0, hslater⟩
  -- upper bound on R*(h)
  have hR : lagrangianBenchmark fmt D ρL h ≤ ((M - h * ρO : ℝ) : EReal) := by
    unfold lagrangianBenchmark
    refine iSup_le fun V => iSup_le fun lam => iSup_le fun hV => ?_
    have hl := hV.1
    have hmono : ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (h * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
        ≤ ((randValue D (trV V) : ℝ≥0∞) : EReal) -
          ((ENNReal.ofReal (h * lam) * randPayO fmt D (trV V) : ℝ≥0∞) : EReal) := by
      rw [trV_value]
      refine EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
      exact mul_le_mul le_rfl (trV_payO_le fmt D V) zero_le zero_le
    refine hmono.trans ?_
    have htop := trV_payO_ne_top fmt D V
    let i : G := ⟨(trV V, lam), hl, by rw [trV_payL]; exact hV.2, htop⟩
    have hd : x (trV V) + h * (ρO - lam * c (trV V)) ≤ M := hdual i
    rw [hxv (trV V), hcv _ htop, ← ENNReal.ofReal_mul (mul_nonneg hh hl), EReal.coe_ennreal_ofReal,
      EReal.coe_ennreal_ofReal, max_eq_left (hx0 _),
      max_eq_left (mul_nonneg (mul_nonneg hh hl) (hc0 _)), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith
  -- weak duality
  have hweak : ∀ μ' : ℝ, 0 ≤ μ' →
      bseValue fmt D ρL ρO ≤ lagrangianBenchmark fmt D ρL μ' + ((μ' * ρO : ℝ) : EReal) := by
    intro μ' hμ'
    have hRle := bench_le D fmt ρL μ'
    have hRge : ((randValue D V0 : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal (μ' * ld) * randPayO fmt D V0 : ℝ≥0∞) : EReal)
          ≤ lagrangianBenchmark fmt D ρL μ' := le_bench D fmt ρL μ' V0 ld hld0 hL0
    obtain ⟨r, hr⟩ : ∃ r : ℝ, lagrangianBenchmark fmt D ρL μ' = (r : EReal) := by
      refine ⟨(lagrangianBenchmark fmt D ρL μ').toReal, (EReal.coe_toReal ?_ ?_).symm⟩
      · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hRle
      · intro hb'
        rw [hb', hxv V0, hcv V0 hV0top, ← ENNReal.ofReal_mul (mul_nonneg hμ' hld0),
          EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, ← EReal.coe_sub] at hRge
        exact absurd hRge (not_le.mpr (EReal.bot_lt_coe _))
    rw [hr, ← EReal.coe_add]
    unfold bseValue
    refine iSup_le fun q => iSup_le fun V₁ => iSup_le fun V₂ => iSup_le fun l1 => iSup_le fun l2 =>
      iSup_le fun hf => ?_
    obtain ⟨hq0, hq1, hl1, hl2, hbud, hL1, hL2⟩ := hf
    have h1q : 0 ≤ 1 - q := by linarith
    rw [hval q V₁ V₂ hq0 hq1, EReal.coe_le_coe_iff]
    -- each branch with positive weight has finite payment
    have branch : ∀ (w lam : ℝ) (V : RandomizedFakeValue), 0 ≤ w → 0 ≤ lam →
        ENNReal.ofReal ρL ≤ ENNReal.ofReal lam * randPayL fmt D V →
        ENNReal.ofReal (w * lam) * randPayO fmt D V ≤ ENNReal.ofReal ρO →
        ∃ k : ℝ, 0 ≤ k ∧ ENNReal.ofReal (w * lam) * randPayO fmt D V = ENNReal.ofReal k ∧
          w * x V ≤ w * r + μ' * k := by
      intro w lam V hw hl hL hb'
      have htop : ENNReal.ofReal (w * lam) * randPayO fmt D V ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb'
      refine ⟨(ENNReal.ofReal (w * lam) * randPayO fmt D V).toReal, ENNReal.toReal_nonneg,
        (ENNReal.ofReal_toReal htop).symm, ?_⟩
      rcases hw.eq_or_lt with hw0 | hwpos
      · rw [← hw0]; simp
      have hlpos : 0 < lam := by
        refine hl.lt_of_ne fun h0 => ?_
        rw [← h0, ENNReal.ofReal_zero, zero_mul] at hL
        exact absurd hL (not_le.mpr (ENNReal.ofReal_pos.2 hρL))
      have hVtop : randPayO fmt D V ≠ ⊤ := by
        intro ht
        rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hwpos hlpos)).ne'] at htop
        exact htop rfl
      have hk : (ENNReal.ofReal (w * lam) * randPayO fmt D V).toReal = w * lam * c V := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hw hl)]
      rw [hk]
      have := le_bench D fmt ρL μ' V lam hl hL
      rw [hr, hxv V, hcv V hVtop, ← ENNReal.ofReal_mul (mul_nonneg hμ' hl), EReal.coe_ennreal_ofReal,
        EReal.coe_ennreal_ofReal, max_eq_left (hx0 _),
        max_eq_left (mul_nonneg (mul_nonneg hμ' hl) (hc0 _)), ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at this
      have := mul_le_mul_of_nonneg_left this hw
      nlinarith
    obtain ⟨k1, hk1, e1, b1⟩ := branch q l1 V₁ hq0 hl1 hL1 (le_trans le_self_add hbud)
    obtain ⟨k2, hk2, e2, b2⟩ := branch (1 - q) l2 V₂ h1q hl2 hL2 (le_trans le_add_self hbud)
    rw [e1, e2, ← ENNReal.ofReal_add hk1 hk2, ENNReal.ofReal_le_ofReal_iff hρO.le] at hbud
    have := mul_le_mul_of_nonneg_left hbud hμ'
    nlinarith
  have heq : bseValue fmt D ρL ρO = lagrangianBenchmark fmt D ρL h + ((h * ρO : ℝ) : EReal) := by
    refine le_antisymm (hweak h hh) ?_
    rw [hM]
    calc lagrangianBenchmark fmt D ρL h + ((h * ρO : ℝ) : EReal)
        ≤ ((M - h * ρO : ℝ) : EReal) + ((h * ρO : ℝ) : EReal) := add_le_add hR le_rfl
      _ = (M : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  exact ⟨h, hh, heq, fun μ' hμ' => heq ▸ hweak μ' hμ'⟩

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_bse_strong_duality := @BudgetedAuctionLearning.Robustness.chk_bse_strong_duality
