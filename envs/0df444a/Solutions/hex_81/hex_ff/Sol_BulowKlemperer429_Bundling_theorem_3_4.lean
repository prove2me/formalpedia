-- Prove2me | solution 1 for BulowKlemperer429.Bundling.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:21:15.760433+00:00
-- url     : https://prove2.me/submissions/1c840494-3b93-4b2a-a572-375302d15451

import Mathlib
import Definitions.hex_10.hex_d1.Def_BulowKlemperer429_Bundling_Revenue
import Definitions.hex_07.hex_ca.Def_MultiItemRev_BundlingOpt_Model
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false
namespace BK_L34
open BulowKlemperer429.Bundling
noncomputable def μ0 : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
instance μ0_prob : IsProbabilityMeasure μ0 := ⟨by simp [μ0, Real.volume_Ioc]⟩
lemma μ0_apply (S : Set ℝ) : μ0 S = volume (S ∩ Set.Ioc 0 1) :=
  Measure.restrict_apply' measurableSet_Ioc
noncomputable def push (f : ℝ → ℝ) : Measure ℝ≥0 := μ0.map (fun u => (f u).toNNReal)
lemma push_apply (f : ℝ → ℝ) (hf : Measurable f) (S : Set ℝ≥0) (hS : MeasurableSet S) :
    push f S = volume ((fun u => (f u).toNNReal) ⁻¹' S ∩ Set.Ioc 0 1) := by
  rw [push, Measure.map_apply hf.real_toNNReal hS, μ0_apply]
lemma push_prob (f : ℝ → ℝ) (hf : Measurable f) : IsProbabilityMeasure (push f) :=
  Measure.isProbabilityMeasure_map hf.real_toNNReal.aemeasurable
lemma push_pred (f : ℝ → ℝ) (hf : Measurable f) (hpos : ∀ u ∈ Set.Ioc (0:ℝ) 1, 0 ≤ f u)
    (P : ℝ → Prop) (hP : MeasurableSet {x : ℝ≥0 | P (x : ℝ)}) :
    push f {x | P (x : ℝ)} = volume ({u | P (f u)} ∩ Set.Ioc 0 1) := by
  rw [push_apply f hf _ hP]
  congr 1
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; rwa [Real.coe_toNNReal _ (hpos u h2)] at h1
  · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; rwa [Real.coe_toNNReal _ (hpos u h2)]
lemma push_null (f : ℝ → ℝ) (hf : Measurable f) (hpos : ∀ u ∈ Set.Ioc (0:ℝ) 1, 0 ≤ f u)
    (hinj : Set.InjOn f (Set.Ioc 0 1)) : NullSingletonClass (push f) := by
  constructor
  intro x
  rw [push_apply f hf _ (measurableSet_singleton x)]
  apply Set.Subsingleton.measure_zero
  intro u hu v hv
  apply hinj hu.2 hv.2
  have h1 : (f u).toNNReal = x := hu.1
  have h2 : (f v).toNNReal = x := hv.1
  have := congrArg (fun y : ℝ≥0 => (y:ℝ)) (h1.trans h2.symm)
  simpa [Real.coe_toNNReal _ (hpos u hu.2), Real.coe_toNNReal _ (hpos v hv.2)] using this
lemma mset_le (t : ℝ) : MeasurableSet {x : ℝ≥0 | t ≤ (x : ℝ)} :=
  measurableSet_le measurable_const measurable_coe_nnreal_real
lemma mset_lt (t : ℝ) : MeasurableSet {x : ℝ≥0 | t < (x : ℝ)} :=
  measurableSet_lt measurable_const measurable_coe_nnreal_real
noncomputable def fY (u : ℝ) : ℝ := 1 / u - 1
lemma fY_meas : Measurable fY := (measurable_const.div measurable_id).sub measurable_const
lemma fY_pos : ∀ u ∈ Set.Ioc (0:ℝ) 1, 0 ≤ fY u := by
  rintro u ⟨h0, h1⟩
  unfold fY
  rw [sub_nonneg, le_div_iff₀ h0]; linarith
lemma Y_tail (s : ℝ) (hs : 0 ≤ s) : push fY {x | s ≤ (x : ℝ)} = ENNReal.ofReal (1 / (1 + s)) := by
  rw [push_pred fY fY_meas fY_pos (fun y => s ≤ y) (mset_le s)]
  have : {u | s ≤ fY u} ∩ Set.Ioc 0 1 = Set.Ioc 0 (1 / (1 + s)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, fY]
    constructor
    · rintro ⟨h, h0, h1⟩
      refine ⟨h0, ?_⟩
      rw [le_sub_iff_add_le, le_div_iff₀ h0] at h
      rw [le_div_iff₀ (by linarith)]; linarith
    · rintro ⟨h0, h1⟩
      rw [le_div_iff₀ (by linarith)] at h1
      refine ⟨?_, h0, ?_⟩
      · rw [le_sub_iff_add_le, le_div_iff₀ h0]; linarith
      · nlinarith
  rw [this, Real.volume_Ioc, sub_zero]
noncomputable def fX (a : ℝ) (u : ℝ) : ℝ := 1 - (1 - a) * u
lemma fX_meas (a : ℝ) : Measurable (fX a) :=
  measurable_const.sub (measurable_const.mul measurable_id)
lemma fX_ge (a : ℝ) (ha1 : a < 1) : ∀ u ∈ Set.Ioc (0:ℝ) 1, a ≤ fX a u := by
  rintro u ⟨h0, h1⟩
  unfold fX; nlinarith
lemma fX_le (a : ℝ) (ha1 : a < 1) : ∀ u ∈ Set.Ioc (0:ℝ) 1, fX a u ≤ 1 := by
  rintro u ⟨h0, h1⟩
  unfold fX; nlinarith
lemma X_tail (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (t : ℝ) :
    push (fX a) {x | t ≤ (x : ℝ)} = ENNReal.ofReal (min 1 ((1 - t) / (1 - a))) := by
  have hpos : ∀ u ∈ Set.Ioc (0:ℝ) 1, 0 ≤ fX a u := fun u hu => ha0.trans (fX_ge a ha1 u hu)
  rw [push_pred (fX a) (fX_meas a) hpos (fun y => t ≤ y) (mset_le t)]
  have hb : 0 < 1 - a := by linarith
  have : {u | t ≤ fX a u} ∩ Set.Ioc 0 1 = Set.Ioc 0 (min 1 ((1 - t) / (1 - a))) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, fX, le_min_iff]
    rw [le_div_iff₀ hb]
    constructor
    · rintro ⟨h, h0, h1⟩; exact ⟨h0, h1, by linarith⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨by linarith, h0, h1⟩
  rw [this, Real.volume_Ioc, sub_zero]
lemma X_gt_one (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : push (fX a) {x | 1 < (x : ℝ)} = 0 := by
  have hpos : ∀ u ∈ Set.Ioc (0:ℝ) 1, 0 ≤ fX a u := fun u hu => ha0.trans (fX_ge a ha1 u hu)
  rw [push_pred (fX a) (fX_meas a) hpos (fun y => 1 < y) (mset_lt 1)]
  have : {u | 1 < fX a u} ∩ Set.Ioc 0 1 = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h hu
    linarith [fX_le a ha1 u hu]
  rw [this, measure_empty]
lemma tq_eq (ν : Measure ℝ≥0) (q c : ℝ) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ t → (ENNReal.ofReal q ≤ ν {x | t ≤ (x:ℝ)} ↔ t ≤ c)) :
    tailQuantile ν q = c := by
  unfold tailQuantile
  have : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal q ≤ ν {x | t ≤ (x:ℝ)}} = Set.Icc 0 c := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0, (h t h0).1 h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨h0, (h t h0).2 h1⟩
  rw [this, csSup_Icc hc]
lemma quad_concave (c0 c1 c2 : ℝ) (h : 0 ≤ c2) :
    ConcaveOn ℝ (Set.Ioo 0 1) (fun q => c0 + c1 * q - c2 * q ^ 2) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg h (sq_nonneg (x - y)))]
lemma Y_regular : BulowKlemperer429.Bundling.IsRegular (push fY) := by
  unfold BulowKlemperer429.Bundling.IsRegular
  refine (quad_concave 1 (-1) 0 le_rfl).congr ?_
  intro q hq
  obtain ⟨hq0, hq1⟩ := hq
  have hc : tailQuantile (push fY) q = 1 / q - 1 := by
    apply tq_eq _ _ _ (by rw [sub_nonneg, le_div_iff₀ hq0]; linarith)
    intro t ht
    rw [Y_tail t ht, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ (by linarith),
      le_sub_iff_add_le, le_div_iff₀ hq0]
    constructor <;> intro h <;> linarith
  simp only [revenueCurve, hc]
  field_simp
  ring
lemma X_regular (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : BulowKlemperer429.Bundling.IsRegular (push (fX a)) := by
  unfold BulowKlemperer429.Bundling.IsRegular
  refine (quad_concave 0 1 (1 - a) (by linarith)).congr ?_
  intro q hq
  obtain ⟨hq0, hq1⟩ := hq
  have hb : 0 < 1 - a := by linarith
  have hc : tailQuantile (push (fX a)) q = 1 - q * (1 - a) := by
    apply tq_eq _ _ _ (by nlinarith)
    intro t ht
    rw [X_tail a ha0 ha1 t, ENNReal.ofReal_le_ofReal_iff', le_min_iff, le_div_iff₀ hb]
    constructor
    · rintro (⟨_, h2⟩ | h)
      · linarith
      · linarith
    · intro h; left; exact ⟨hq1.le, by linarith⟩
  simp only [revenueCurve, hc]
  ring
lemma term_le (p y y' : ℝ≥0) :
    (if p ≤ y' then (1:ℝ) else 0) * (y:ℝ) - (if p ≤ y' then (p:ℝ) else 0) ≤
      (if p ≤ y then (1:ℝ) else 0) * (y:ℝ) - (if p ≤ y then (p:ℝ) else 0) := by
  by_cases h1 : p ≤ y' <;> by_cases h2 : p ≤ y <;>
    simp only [h1, h2, ↓reduceIte, one_mul, zero_mul, sub_zero, le_refl]
  · have := NNReal.coe_lt_coe.mpr (not_le.mp h2); linarith
  · have := NNReal.coe_le_coe.mpr h2; linarith
lemma rev_ge {ι : Type} [Fintype ι] (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]
    (P : ι → ℝ≥0) :
    ∑ i, (P i : ℝ≥0∞) * ν i {x | P i ≤ x} ≤ MultiItemRev.BundlingOpt.Rev (Measure.pi ν) := by
  classical
  let M : MultiItemRev.BundlingOpt.Mechanism ι :=
    ⟨fun x i => if P i ≤ x i then 1 else 0, fun x => ∑ i, if P i ≤ x i then (P i : ℝ) else 0⟩
  have hs_nn : ∀ x, 0 ≤ M.s x := fun x =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp
  have hM : MultiItemRev.BundlingOpt.IsAdmissible M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x i; dsimp only [M]; split_ifs <;> norm_num
    · intro x x'
      unfold MultiItemRev.BundlingOpt.buyerPayoff
      dsimp only [M]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => term_le (P i) (x i) (x' i)
    · intro x
      unfold MultiItemRev.BundlingOpt.buyerPayoff
      dsimp only [M]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases h : P i ≤ x i
      · simp only [h, ↓reduceIte, one_mul, sub_nonneg]; exact_mod_cast h
      · simp [h]
    · exact Finset.measurable_sum _ fun i _ =>
        Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
          measurable_const measurable_const
  refine le_trans ?_ (le_iSup₂ (f := fun (M : MultiItemRev.BundlingOpt.Mechanism ι) (_ : MultiItemRev.BundlingOpt.IsAdmissible M) =>
    (MultiItemRev.BundlingOpt.expRevenue (Measure.pi ν) M).toENNReal) M hM)
  have hneg : ∫⁻ x, ENNReal.ofReal (-M.s x) ∂(Measure.pi ν) = 0 := by
    rw [lintegral_congr (fun x => ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 (hs_nn x)))]
    exact lintegral_zero
  have hpos : ∫⁻ x, ENNReal.ofReal (M.s x) ∂(Measure.pi ν) =
      ∑ i, (P i : ℝ≥0∞) * ν i {x | P i ≤ x} := by
    have hmeas : ∀ i, MeasurableSet {x : ι → ℝ≥0 | P i ≤ x i} := fun i =>
      measurableSet_le measurable_const (measurable_pi_apply i)
    rw [lintegral_congr (g := fun x => ∑ i, ({x : ι → ℝ≥0 | P i ≤ x i}.indicator
        (fun _ => (P i : ℝ≥0∞)) x))]
    · rw [lintegral_finsetSum _ (fun i _ => (measurable_const.indicator (hmeas i)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_indicator_const (hmeas i)]
      congr 1
      exact (measurePreserving_eval ν i).measure_preimage
        (measurableSet_le measurable_const measurable_id).nullMeasurableSet
    · intro x
      dsimp only [M]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs <;> simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> simp
  unfold MultiItemRev.BundlingOpt.expRevenue
  rw [hneg, hpos]
  simp
lemma tv_meas : Measurable (totalValue : (Fin 2 → ℝ≥0) → ℝ≥0) := by
  unfold totalValue; fun_prop
lemma brev_le_one (ν : Fin 2 → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ν 0 {x | 1 < (x:ℝ)} = 0)
    (h1 : ∀ s : ℝ, 0 ≤ s → ν 1 {x | s ≤ (x:ℝ)} = ENNReal.ofReal (1 / (1 + s))) :
    BREV ν ≤ 1 := by
  unfold BREV postedRevenue
  refine iSup_le fun t => ?_
  have hm : MeasurableSet {x : ℝ≥0 | t ≤ x} := measurableSet_Ici
  rw [bundleLaw, Measure.map_apply tv_meas hm]
  by_cases ht : (t:ℝ) ≤ 1
  · have : (t:ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.2 (by exact_mod_cast ht)
    calc (t:ℝ≥0∞) * _ ≤ 1 * 1 := mul_le_mul' this prob_le_one
      _ = 1 := one_mul 1
  · push Not at ht
    have hsub : totalValue ⁻¹' {x | t ≤ x} ⊆
        (Function.eval (1 : Fin 2) ⁻¹' {x : ℝ≥0 | (t:ℝ) - 1 ≤ (x:ℝ)}) ∪
          (Function.eval (0 : Fin 2) ⁻¹' {x : ℝ≥0 | 1 < (x:ℝ)}) := by
      intro v hv
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, totalValue, Fin.sum_univ_two,
        Set.mem_union, Function.eval] at hv ⊢
      have : (t:ℝ) ≤ (v 0 : ℝ) + v 1 := by exact_mod_cast hv
      by_cases h : 1 < (v 0 : ℝ)
      · right; exact h
      · left; push Not at h; linarith
    calc (t:ℝ≥0∞) * Measure.pi ν (totalValue ⁻¹' {x | t ≤ x})
        ≤ t * (Measure.pi ν (Function.eval (1 : Fin 2) ⁻¹' {x : ℝ≥0 | (t:ℝ) - 1 ≤ (x:ℝ)}) +
            Measure.pi ν (Function.eval (0 : Fin 2) ⁻¹' {x : ℝ≥0 | 1 < (x:ℝ)})) := by
          gcongr
          exact (measure_mono hsub).trans (measure_union_le _ _)
      _ = t * ENNReal.ofReal (1 / t) := by
          rw [(measurePreserving_eval ν 1).measure_preimage (mset_le _).nullMeasurableSet,
            (measurePreserving_eval ν 0).measure_preimage (mset_lt _).nullMeasurableSet, h0,
            add_zero, h1 _ (by linarith)]
          congr 3; ring
      _ = 1 := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
            mul_one_div_cancel (ne_of_gt (by linarith))]
          simp
lemma brev_pos (ν : Fin 2 → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)] (a : ℝ≥0)
    (ha : 0 < a) (h : ν 0 {x | a ≤ x} = 1) : 0 < BREV ν := by
  unfold BREV postedRevenue
  refine lt_of_lt_of_le ?_ (le_iSup _ a)
  have hm : MeasurableSet {x : ℝ≥0 | a ≤ x} := measurableSet_Ici
  rw [bundleLaw, Measure.map_apply tv_meas hm]
  have hsub : Function.eval (0 : Fin 2) ⁻¹' {x : ℝ≥0 | a ≤ x} ⊆ totalValue ⁻¹' {x | a ≤ x} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, totalValue, Fin.sum_univ_two,
      Function.eval] at hv ⊢
    exact hv.trans le_self_add
  have h2 : Measure.pi ν (Function.eval (0 : Fin 2) ⁻¹' {x : ℝ≥0 | a ≤ x}) = 1 := by
    rw [(measurePreserving_eval ν 0).measure_preimage hm.nullMeasurableSet, h]
  have h3 : 1 ≤ Measure.pi ν (totalValue ⁻¹' {x | a ≤ x}) := h2 ▸ measure_mono hsub
  have : (0:ℝ≥0∞) < a := by exact_mod_cast ha
  exact lt_of_lt_of_le (by simpa using this) (mul_le_mul' le_rfl h3)
end BK_L34
open BulowKlemperer429.Bundling BK_L34 in
theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ ν : Fin 2 → Measure ℝ≥0,
      (∀ j, IsProbabilityMeasure (ν j)) ∧ (∀ j, NullSingletonClass (ν j)) ∧
      (∀ j, IsRegular (ν j)) ∧ 0 < BREV ν ∧
      ENNReal.ofReal (2 - ε) * BREV ν ≤ MultiItemRev.BundlingOpt.Rev (Measure.pi ν) := by
  intro ε hε
  set T : ℝ := max 1 (2 / ε) with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : 2 / ε ≤ T := le_max_right _ _
  set a : ℝ := T / (T + 1) with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [hadef, div_lt_one (by linarith)]; linarith
  have hXpos : ∀ u ∈ Set.Ioc (0:ℝ) 1, 0 ≤ fX a u := fun u hu => ha0.le.trans (fX_ge a ha1 u hu)
  have hYinj : Set.InjOn fY (Set.Ioc 0 1) := by
    intro u hu v hv h
    simp only [fY, sub_left_inj] at h
    have := hu.1.ne'; have := hv.1.ne'
    field_simp at h; linarith
  have hXinj : Set.InjOn (fX a) (Set.Ioc 0 1) := by
    intro u _ v _ h
    simp only [fX, sub_right_inj] at h
    exact mul_left_cancel₀ (by linarith) h
  have hprob : ∀ j, IsProbabilityMeasure (![push (fX a), push fY] j) :=
    Fin.forall_fin_two.2 ⟨push_prob _ (fX_meas a), push_prob _ fY_meas⟩
  have hXa : push (fX a) {x | a ≤ (x:ℝ)} = 1 := by
    rw [X_tail a ha0.le ha1, div_self (by linarith)]; simp
  have hXa' : push (fX a) {x | a.toNNReal ≤ x} = 1 := by
    simpa only [Real.toNNReal_le_iff_le_coe] using hXa
  have hYT : push fY {x | T.toNNReal ≤ x} = ENNReal.ofReal (1 / (1 + T)) := by
    simpa only [Real.toNNReal_le_iff_le_coe] using Y_tail T (by linarith)
  have hBle : BREV ![push (fX a), push fY] ≤ 1 :=
    brev_le_one _ (X_gt_one a ha0.le ha1) (fun s hs => Y_tail s hs)
  refine ⟨![push (fX a), push fY], hprob,
    Fin.forall_fin_two.2 ⟨push_null _ (fX_meas a) hXpos hXinj, push_null _ fY_meas fY_pos hYinj⟩,
    Fin.forall_fin_two.2 ⟨X_regular a ha0.le ha1, Y_regular⟩,
    brev_pos _ a.toNNReal (Real.toNNReal_pos.2 ha0) hXa', ?_⟩
  have hrev := rev_ge ![push (fX a), push fY] ![a.toNNReal, T.toNNReal]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hrev
  rw [hXa', hYT, mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ ha0.le, Real.coe_toNNReal _ (by linarith),
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add ha0.le (by positivity)] at hrev
  refine le_trans ?_ hrev
  calc ENNReal.ofReal (2 - ε) * BREV ![push (fX a), push fY] ≤ ENNReal.ofReal (2 - ε) * 1 := by
        gcongr
    _ = ENNReal.ofReal (2 - ε) := mul_one _
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hTp : 0 < T + 1 := by linarith
        have h2 : 2 ≤ ε * T := by rw [div_le_iff₀ hε] at hT2; linarith
        have : a + T * (1 / (1 + T)) = 2 - 2 / (T + 1) := by
          rw [hadef]; field_simp; ring
        rw [this]
        have : 2 / (T + 1) ≤ ε := by rw [div_le_iff₀ hTp]; linarith
        linarith
