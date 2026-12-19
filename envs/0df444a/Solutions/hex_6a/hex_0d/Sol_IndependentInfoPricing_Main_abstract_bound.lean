-- Prove2me | solution 1 for IndependentInfoPricing.Main.abstract_bound
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:56.934357+00:00
-- url     : https://prove2.me/submissions/18df14ca-9cce-4f39-a949-9cef76c82300

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main
open Filter Topology

section
variable {ι : Type} [Fintype ι]

private def posCone (ι : Type) := {x : Values ι | ∀ i, 0 < x i}

private lemma strict_bound (W : Measure (Values ι)) [IsProbabilityMeasure W]
    (hW : ∀ᵐ x ∂W, x ∈ posCone ι) (m : DirectMechanism ι) (hm : ClassicalOn (posCone ι) m)
    {e : ℝ} (he : 0 < e) :
    revenue W m ≤ ENNReal.ofReal (1+e) * optClassical W +
      ENNReal.ofReal ((e+e^2) * Fintype.card ι) := by
  let T := {x : Values ι | ∀ i, 0 ≤ x i}
  let g (x : Values ι) : Values ι := fun i => (1+e)*x i + e^2
  have hg (x : Values ι) (hx : x ∈ T) : g x ∈ posCone ι := by
    intro i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx i)) (by positivity)
  have h0 : (0 : Values ι) ∈ T := fun _ => le_rfl
  let a (x : Values ι) := m.allocation (g x)
  let s (x : Values ι) := ∑ i, a x i
  let P (x : Values ι) := m.price (g x)
  let C := e^2 * s 0 - P 0
  let d : DirectMechanism ι := ⟨a, fun x => (P x - e^2 * s x + C)/(1+e)⟩
  have hd : 0 < 1 + e := by linarith
  have trans (x z : Values ι) : dot (g x) (m.allocation z) =
      (1+e) * dot x (m.allocation z) + e^2 * ∑ i, m.allocation z i := by
    simp only [dot, g, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : 0 ≤ C := by
    have hu := hm.2.2 _ (hg _ h0)
    rw [trans] at hu
    simpa [C,s,a,P,dot] using hu
  have heq (x z : Values ι) : (1+e) * (dot x (d.allocation z) - d.price z) =
      dot (g x) (m.allocation (g z)) - m.price (g z) - C := by
    rw [trans]
    simp only [d,a,s,P]
    field_simp
    ring
  have hic : AdditiveICOn T d := by
    intro x hx z hz
    apply le_of_mul_le_mul_left _ hd
    rw [heq,heq]
    exact sub_le_sub_right (hm.2.1 _ (hg _ hx) _ (hg _ hz)) _
  have hp0 : d.price 0 = 0 := by simp [d,C]
  have hc : ClassicalOn T d := by
    have hg' : Measurable (fun x : T => (⟨g x.val,hg x.val x.property⟩ : posCone ι)) := by
      apply Measurable.subtype_mk
      refine measurable_pi_lambda _ fun i => ?_
      exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_subtype_coe)).add measurable_const
    have ha : Measurable (fun x : T => a x.val) := hm.1.1.comp hg'
    have hp : Measurable (fun x : T => P x.val) := hm.1.2.1.comp hg'
    have hs : Measurable (fun x : T => s x.val) :=
      Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp ha
    refine ⟨⟨ha, ((hp.sub (measurable_const.mul hs)).add measurable_const).div_const _, ?_⟩, hic, ?_⟩
    · intro x hx
      refine ⟨?_, (hm.1.2.2 _ (hg _ hx)).2⟩
      have h := hic _ h0 _ hx
      rw [hp0] at h
      simpa [dot] using h
    · intro x hx
      refine le_trans ?_ (hic _ hx _ h0)
      rw [hp0, sub_zero, dot]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (((hm.1.2.2 _ (hg _ h0)).2 i).1)
  have hpt (x : Values ι) (hx : x ∈ posCone ι) :
      m.price x ≤ (1+e) * d.price x + (e+e^2) * Fintype.card ι := by
    have hx' : x ∈ T := fun i => (hx i).le
    have h1 := hm.2.1 x hx _ (hg _ hx')
    have h2 := hm.2.1 _ (hg _ hx') x hx
    rw [trans, trans] at h2
    have hsum : s x ≤ (Fintype.card ι:ℝ) := by
      have hle : (∑ i, a x i) ≤ ∑ _i : ι, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        ((hm.1.2.2 _ (hg _ hx')).2 i).2
      simpa [s] using hle
    have hdiff : m.price x ≤ P x + e * Fintype.card ι := by
      have hnn : 0 ≤ ∑ i, m.allocation x i := Finset.sum_nonneg fun i _ => ((hm.1.2.2 x hx).2 i).1
      apply le_of_mul_le_mul_left _ he
      change dot x (a x) - P x ≤ dot x (m.allocation x) - m.price x at h1
      change (1+e)*dot x (m.allocation x) + e^2*(∑ i,m.allocation x i) - m.price x ≤
        (1+e)*dot x (a x) + e^2*s x - P x at h2
      nlinarith only [h2, mul_le_mul_of_nonneg_left h1 hd.le, mul_nonneg (sq_nonneg e) hnn,
        mul_le_mul_of_nonneg_left hsum (sq_nonneg e)]
    change _ ≤ (1+e)*((P x-e^2*s x+C)/(1+e)) + _
    rw [mul_div_cancel₀ _ hd.ne']
    linarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg e)]
  have hb : revenue W d ≤ optClassical W := le_iSup_of_le d (le_iSup_of_le hc le_rfl)
  refine le_trans ?_ (add_le_add (mul_le_mul_right hb _) le_rfl)
  rw [revenue, revenue, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hn : 0 ≤ (e+e^2) * Fintype.card ι := by positivity
  apply le_trans (b := ∫⁻ x, ENNReal.ofReal (1+e) * ENNReal.ofReal (d.price x) +
    ENNReal.ofReal ((e+e^2)*Fintype.card ι) ∂W)
  · apply lintegral_mono_ae
    filter_upwards [hW] with x hx
    apply le_trans (ENNReal.ofReal_le_ofReal (hpt x hx))
    rw [ENNReal.ofReal_add (mul_nonneg hd.le (hc.1.2.2 x (fun i => (hx i).le)).1) hn,
      ENNReal.ofReal_mul hd.le]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

private lemma strict_to_closed (W : Measure (Values ι)) [IsProbabilityMeasure W]
    (hW : ∀ᵐ x ∂W, x ∈ posCone ι) (m : DirectMechanism ι) (hm : ClassicalOn (posCone ι) m) :
    revenue W m ≤ optClassical W := by
  have h1 : Tendsto (fun e : ℝ => ENNReal.ofReal (1+e)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : Continuous (fun e : ℝ => ENNReal.ofReal (1+e)) := ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    simpa using (h.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have h2 : Tendsto (fun e : ℝ => ENNReal.ofReal ((e+e^2)*Fintype.card ι)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Continuous (fun e : ℝ => ENNReal.ofReal ((e+e^2)*Fintype.card ι)) :=
      ENNReal.continuous_ofReal.comp (show Continuous (fun e : ℝ => (e+e^2)*Fintype.card ι) by fun_prop)
    simpa using (h.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have h := (ENNReal.Tendsto.mul_const (b := optClassical W) h1 (.inl one_ne_zero)).add h2
  rw [one_mul,add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with e he
  exact strict_bound W hW m hm he

private lemma dot_rev (v x : Values ι) : dot v (1-x) = (∑ i, v i) + dot (-v) x := by
  rw [dot, dot, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private lemma reflect_ok {T : Set (Values ι)} {m : DirectMechanism ι} (h : RelaxedOn T m) :
    RelaxedOn (reflectDomain T) (reflectMechanism m) := by
  let r : reflectDomain T → T := fun v => ⟨-v.val,v.property⟩
  have hr : Measurable r := measurable_subtype_coe.neg.subtype_mk
  refine ⟨⟨measurable_const.sub (h.1.1.comp hr), h.1.2.1.comp hr, ?_⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨hp, hx⟩ := h.1.2.2 (-v) hv
    refine ⟨hp, fun i => ?_⟩
    simp only [reflectMechanism, Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
    constructor <;> linarith [(hx i).1,(hx i).2]
  · intro v hv w hw
    simp only [reflectMechanism, dot_rev]
    linarith [h.2.1 (-v) hv (-w) hw]
  · intro v hv
    have hu := h.2.2 (-v) hv
    simp only [outside, Pi.neg_apply, Finset.sum_neg_distrib, max_le_iff] at hu
    simp only [outside, reflectMechanism, dot_rev, max_le_iff]
    constructor <;> linarith [hu.1, hu.2]

private lemma probability_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L : Set ℝ} (hl : D L ≠ 0) :
    IsProbabilityMeasure (conditionalLaw D L) := by
  constructor
  rw [conditionalLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hl (measure_ne_top D L)]

private lemma cond_scale (D : Measure ℝ) [IsProbabilityMeasure D] (A : Set ℝ) :
    D A • conditionalLaw D A = D.restrict A := by
  rw [conditionalLaw, smul_smul]
  by_cases h : D A = 0
  · rw [h,zero_mul,zero_smul,Measure.restrict_eq_zero.mpr h]
  rw [ENNReal.mul_inv_cancel h (measure_ne_top D A), one_smul]

private lemma reflect_prob (F : Marginals ι) (hf : ProbabilityMarginals F) :
    ProbabilityMarginals (reflectedMarginals F) := by
  intro i
  have := hf i
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private lemma reflect_law (F : Marginals ι) (hf : ProbabilityMarginals F) :
    productLaw (reflectedMarginals F) = Measure.map (fun v => -v) (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  exact (Measure.pi_map_pi (μ := F) (f := fun _ (x:ℝ) => -x) (fun i => by fun_prop)).symm

variable [DecidableEq ι]

private def joinOrth (S : Finset ι) (x : Values S) (y : Values {i // i ∉ S}) : Values ι :=
  fun i => if h : i ∈ S then x ⟨i,h⟩ else y ⟨i,h⟩

private lemma join_dot (S : Finset ι) (x : Values S) (y : Values {i // i ∉ S}) (a : Values ι) :
    dot (joinOrth S x y) a = dot x (fun i : S => a i) +
      ∑ i ∈ Finset.univ \ S, joinOrth S x y i * a i := by
  rw [dot, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  congr 1
  rw [Finset.sum_subtype S (p := fun i => i ∈ S) (by simp)]
  exact Finset.sum_congr rfl fun i _ => by simp [joinOrth,i.property]

private lemma slice_payment (S : Finset ι) (y : Values {i // i ∉ S}) (hy : ∀ i, y i < 0)
    (W : Measure (Values S)) [IsProbabilityMeasure W] (hW : ∀ᵐ x ∂W, x ∈ posCone S)
    (m : DirectMechanism ι) (hm : RelaxedOn (orthant S) m) :
    (∫⁻ x, ENNReal.ofReal (m.price (joinOrth S x y)) ∂W) ≤ optClassical W := by
  let j (x : Values S) := joinOrth S x y
  have hj (x : Values S) (hx : x ∈ posCone S) : j x ∈ orthant S := by
    intro i
    unfold j joinOrth
    by_cases h : i ∈ S
    · simp [h,hx ⟨i,h⟩]
    · simp [h,hy ⟨i,h⟩]
  let A (x : Values S) := m.allocation (j x)
  let B (x : Values S) := ∑ i ∈ Finset.univ \ S, j 0 i * A x i
  let d : DirectMechanism S := ⟨fun x i => A x i, fun x => m.price (j x) - B x⟩
  have hneg (x : Values S) (hx : x ∈ posCone S) : B x ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg ?_
      (((hm.1.2.2 _ (hj _ hx)).2 i).1)
    have he := (Finset.mem_sdiff.mp hi).2
    simpa [j,joinOrth,he] using (hy ⟨i,he⟩).le
  have util (x z : Values S) : dot x (d.allocation z) - d.price z =
      dot (j x) (m.allocation (j z)) - m.price (j z) := by
    have he : B z = ∑ i ∈ Finset.univ \ S, j x i * A z i := by
      exact Finset.sum_congr rfl fun i hi => by simp [j,joinOrth,(Finset.mem_sdiff.mp hi).2]
    simp only [d,he,A,j,join_dot]
    ring
  have hc : ClassicalOn (posCone S) d := by
    have hmeas : Measurable (fun x : posCone S => (⟨j x.val,hj _ x.property⟩ : orthant S)) := by
      apply Measurable.subtype_mk
      refine measurable_pi_lambda _ fun i => ?_
      unfold j joinOrth
      split_ifs with h
      · exact (measurable_pi_apply (⟨i,h⟩ : S)).comp measurable_subtype_coe
      · exact measurable_const
    have ha : Measurable (fun x : posCone S => A x.val) := hm.1.1.comp hmeas
    have hp : Measurable (fun x : posCone S => m.price (j x.val)) := hm.1.2.1.comp hmeas
    have hb : Measurable (fun x : posCone S => B x.val) := Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp ha)
    refine ⟨⟨measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp ha), hp.sub hb,
      fun x hx => ⟨sub_nonneg.mpr ((hneg x hx).trans (hm.1.2.2 _ (hj x hx)).1),
        fun i => (hm.1.2.2 _ (hj x hx)).2 i⟩⟩, ?_, ?_⟩
    · intro x hx z hz
      rw [util,util]
      exact hm.2.1 _ (hj _ hx) _ (hj _ hz)
    · intro x hx
      rw [util]
      exact (le_max_left _ _).trans (hm.2.2 _ (hj _ hx))
  refine le_trans ?_ (strict_to_closed W hW d hc)
  apply lintegral_mono_ae
  filter_upwards [hW] with x hx
  apply ENNReal.ofReal_le_ofReal
  change m.price (j x) ≤ m.price (j x) - B x
  linarith [hneg x hx]

private lemma pos_bound (S : Finset ι) (F : Marginals ι) (hF : ProbabilityMarginals F)
    (hp : ∀ i ∈ S, ∀ᵐ x ∂F i, 0 < x) (hn : ∀ i ∉ S, ∀ᵐ x ∂F i, x < 0)
    (m : DirectMechanism ι) (hm : RelaxedOn (orthant S) m) :
    revenue (productLaw F) m ≤ optClassical (productLaw (fun i : S => F i)) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let X := Measure.pi (fun i : S => F i)
  let Y := Measure.pi (fun i : {i // i ∉ S} => F i)
  have hX : ∀ᵐ x ∂X, x ∈ posCone S := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun j : S => F j) i).ae (hp i i.property)
  have hY : ∀ᵐ y ∂Y, ∀ i, y i < 0 := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun j : {i // i ∉ S} => F j) i).ae (hn i i.property)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)
  have mp : MeasurePreserving e.symm (X.prod Y) (Measure.pi F) := by
    convert (measurePreserving_piEquivPiSubtypeProd F (fun i => i ∈ S)).symm e using 1
    unfold X Y
    congr 2 <;> exact Subsingleton.elim _ _
  have mp' : MeasurePreserving Prod.swap (Y.prod X) (X.prod Y) := Measure.measurePreserving_swap
  have he : MeasurableEmbedding (@Prod.swap (Values {i // i ∉ S}) (Values S)) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [revenue,productLaw,← mp.lintegral_comp_emb e.symm.measurableEmbedding,
    ← mp'.lintegral_comp_emb he]
  apply le_trans (lintegral_prod_le _)
  apply le_trans (b := ∫⁻ _y, optClassical X ∂Y)
  · apply lintegral_mono_ae
    filter_upwards [hY] with y hy
    exact slice_payment S y hy X hX m hm
  rw [lintegral_const,measure_univ,mul_one]
  exact le_rfl

private def sideSet (S : Finset ι) (i : ι) : Set ℝ := if i ∈ S then Set.Ioi 0 else Set.Iio 0

private lemma sideMeas (S : Finset ι) (i : ι) : MeasurableSet (sideSet S i) := by
  unfold sideSet; split; exact measurableSet_Ioi; exact measurableSet_Iio

private lemma sign_eq (F : Marginals ι) (S : Finset ι) :
    signWeight F S = ∏ i, F i (sideSet S i) := by
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [sideSet,h]

private lemma sign_mem {v : Values ι} {S : Finset ι} (h : ∀ i, v i ∈ sideSet S i) (i : ι) :
    (i ∈ S → 0 < v i) ∧ (i ∉ S → v i < 0) := by
  constructor <;> intro hi <;> simpa [sideSet,hi] using h i

private def part (F : Marginals ι) (S : Finset ι) : Marginals ι :=
  fun i => conditionalLaw (F i) (sideSet S i)

private lemma orthant_eq (S : Finset ι) : orthant S = Set.univ.pi (sideSet S) := by
  ext v
  simp [orthant, Set.mem_pi, sideSet]
  exact forall_congr' fun i => by by_cases h : i ∈ S <;> simp [h]

private lemma orthant_m (S : Finset ι) : MeasurableSet (orthant S) := by
  rw [orthant_eq]
  exact MeasurableSet.pi (Set.to_countable _) fun i _ => sideMeas S i

private lemma law_eq (F : Marginals ι) (S : Finset ι) : orthantLaw F S = productLaw (part F S) := by
  unfold orthantLaw
  congr 1
  funext i
  by_cases h : i ∈ S
  · simp [h,part,sideSet,positiveBranch]
  · simp only [if_neg h,part,sideSet,negativeBranch]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

private lemma part_support (F : Marginals ι) (S : Finset ι) (i : ι) :
    ∀ᵐ x ∂part F S i, x ∈ sideSet S i := by
  rw [ae_iff, part, conditionalLaw, Measure.smul_apply]
  change _ • ((F i).restrict (sideSet S i)) (sideSet S i)ᶜ = 0
  rw [Measure.restrict_apply (sideMeas S i).compl]
  simp

private lemma part_probability (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) : ProbabilityMarginals (part F S) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  rw [sign_eq] at hs
  exact fun i => probability_cond (Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _))

private lemma restricted_law (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) :
    (productLaw F).restrict (orthant S) = signWeight F S • orthantLaw F S := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have : ∀ i, IsProbabilityMeasure (part F S i) := part_probability F hF S hs
  rw [law_eq,orthant_eq,productLaw,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro B hB
  rw [Measure.smul_apply,smul_eq_mul,productLaw,Measure.pi_pi,sign_eq,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    change (F i (sideSet S i) • conditionalLaw (F i) (sideSet S i)) (B i) = _
    rw [cond_scale]

private lemma bound_orth (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) :
    optRelOn (orthant S) (orthantLaw F S) ≤ min (positiveClassical F S) (negativeClassical F S) := by
  let G := part F S
  let T := Finset.univ \ S
  have hG : ProbabilityMarginals G := part_probability F hF S hs
  have hp (i : ι) (hi : i ∈ S) : ∀ᵐ x ∂G i, 0 < x := by
    simpa only [sideSet, if_pos hi, Set.mem_Ioi] using part_support F S i
  have hn (i : ι) (hi : i ∉ S) : ∀ᵐ x ∂G i, x < 0 := by
    simpa only [sideSet, if_neg hi, Set.mem_Iio] using part_support F S i
  rw [law_eq]
  refine iSup_le fun m => iSup_le fun hm => le_min ?_ ?_
  · have he : (fun i : S => G i) = (fun i : S => positiveBranch (F i)) := by
      funext i; simp [G,part,sideSet,i.property,positiveBranch]
    have h := pos_bound S G hG hp hn m hm
    rw [he] at h; exact h
  have ht : reflectDomain (orthant S) = orthant T := by
    ext v
    change (∀ i, if i ∈ S then 0 < (-v) i else (-v) i < 0) ↔
      (∀ i, if i ∈ T then 0 < v i else v i < 0)
    exact forall_congr' fun i => by by_cases hi : i ∈ S <;> simp [T,hi]
  have hm' := reflect_ok hm
  rw [ht] at hm'
  have hp' (i : ι) (hi : i ∈ T) : ∀ᵐ x ∂reflectedMarginals G i, 0 < x := by
    rw [reflectedMarginals,ae_map_iff (by fun_prop) measurableSet_Ioi]
    simpa using hn i (Finset.mem_sdiff.mp hi).2
  have hn' (i : ι) (hi : i ∉ T) : ∀ᵐ x ∂reflectedMarginals G i, x < 0 := by
    rw [reflectedMarginals,ae_map_iff (by fun_prop) measurableSet_Iio]
    simpa using hp i (by simpa [T] using hi)
  have h := pos_bound T (reflectedMarginals G) (reflect_prob G hG) hp' hn' _ hm'
  have he : (fun i : T => reflectedMarginals G i) = (fun i : T => negativeBranch (F i)) := by
    funext i; simp [reflectedMarginals,G,part,sideSet,negativeBranch,(Finset.mem_sdiff.mp i.property).2]
  rw [he,reflect_law G hG,revenue,measurableEmbedding_neg.lintegral_map] at h
  simp only [reflectMechanism, neg_neg] at h
  exact h

private lemma global_le_orth {F : Marginals ι} {S : Finset ι} {m : DirectMechanism ι}
    (hm : RelaxedOn Set.univ m) : revenue (orthantLaw F S) m ≤ optRelOn (orthant S) (orthantLaw F S) := by
  have em : Measurable (fun x : orthant S => (⟨x.val,Set.mem_univ _⟩ : (Set.univ : Set (Values ι)))) :=
    measurable_subtype_coe.subtype_mk
  have h : RelaxedOn (orthant S) m := ⟨⟨hm.1.1.comp em,hm.1.2.1.comp em,
    fun v _ => hm.1.2.2 v (Set.mem_univ _)⟩,fun v _ w _ => hm.2.1 v (Set.mem_univ _) w (Set.mem_univ _),
    fun v _ => hm.2.2 v (Set.mem_univ _)⟩
  exact le_iSup_of_le m (le_iSup_of_le h le_rfl)

private lemma mass_orth (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι) :
    productLaw F (orthant S) = signWeight F S := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  rw [orthant_eq,productLaw,Measure.pi_pi,sign_eq]

private lemma orth_relax {Q : ℕ} (F : Marginals (Fin Q))
    (hF : ProbabilityMarginals F) (hz : ∀ i, F i {0} = 0) :
    (∀ S : Finset (Fin Q), signWeight F S ≠ 0 →
      optRelOn (orthant S) (orthantLaw F S) ≤ min (positiveClassical F S) (negativeClassical F S)) ∧
    optRel (productLaw F) ≤ signExpectation F (fun S => min (positiveClassical F S) (negativeClassical F S)) ∧
    (∀ S : Finset (Fin Q), signWeight F S = 1 →
      optRel (productLaw F) ≤ min (positiveClassical F S) (negativeClassical F S)) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have : IsProbabilityMeasure (productLaw F) := by unfold productLaw; infer_instance
  refine ⟨bound_orth F hF, ?_, ?_⟩
  · refine iSup_le fun m => iSup_le fun hm => ?_
    have hd : (↑(Finset.univ : Finset (Finset (Fin Q))) : Set (Finset (Fin Q))).PairwiseDisjoint orthant := by
      intro S _ T _ hne
      apply Set.disjoint_left.mpr
      intro v hs ht
      apply hne
      ext i
      have hx := hs i
      have hy := ht i
      by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [a,b] at hx hy ⊢ <;> linarith
    have hall : ∀ᵐ v ∂productLaw F, v ∈ ⋃ S ∈ (Finset.univ : Finset (Finset (Fin Q))), orthant S := by
      have hae : ∀ᵐ v ∂Measure.pi F, ∀ i, v i ≠ 0 := ae_all_iff.mpr fun i =>
        (Measure.quasiMeasurePreserving_eval F i).ae (show ∀ᵐ x ∂F i, x ≠ 0 by simpa [ae_iff] using hz i)
      filter_upwards [hae] with v hv
      refine Set.mem_iUnion₂.mpr ⟨Finset.univ.filter (fun i => 0 < v i),Finset.mem_univ _,?_⟩
      intro i
      rcases lt_or_gt_of_ne (hv i) with h | h
      · simp [h,h.not_gt]
      · simp [h]
    rw [revenue, ← Measure.restrict_eq_self_of_ae_mem hall, lintegral_biUnion_finset hd
      (fun S _ => orthant_m S),signExpectation,Finset.powerset_univ]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hs : signWeight F S = 0
    · rw [Measure.restrict_eq_zero.mpr ((mass_orth F hF S).trans hs),lintegral_zero_measure]
      exact bot_le
    rw [restricted_law F hF S hs, lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_right ((global_le_orth hm).trans (bound_orth F hF S hs)) _
  intro S hs
  have hall : ∀ᵐ v ∂productLaw F, v ∈ orthant S := mem_ae_iff.mpr
    ((prob_compl_eq_zero_iff (orthant_m S)).mpr ((mass_orth F hF S).trans hs))
  have hn : signWeight F S ≠ 0 := by rw [hs]; exact one_ne_zero
  have he := restricted_law F hF S hn
  rw [Measure.restrict_eq_self_of_ae_mem hall,hs,one_smul] at he
  rw [he]
  exact iSup_le fun m => iSup_le fun hm => (global_le_orth hm).trans (bound_orth F hF S hn)


end

section
private abbrev Grid := {q : ℚ // 0 ≤ q}

private def priceStep (p : ℝ → ℝ) (c : ℝ) (q : Grid) : ℝ → ℝ≥0∞ :=
  (Set.Ici ((q.val:ℝ)/c)).indicator (fun _ => ENNReal.ofReal (p q.val))

private def gridMax (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) (x : ℝ) : ℝ≥0∞ :=
  U.sup fun q => priceStep p c q x

private lemma grid_meas (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) : Measurable (gridMax p c U) := by
  induction U using Finset.induction_on with
  | empty => unfold gridMax; simp only [Finset.sup_empty]; exact measurable_const
  | @insert q U h ih =>
    have hm : Measurable (priceStep p c q) := measurable_const.indicator measurableSet_Ici
    unfold gridMax; simp only [Finset.sup_insert]
    exact hm.sup ih

private lemma one_good (D : Measure ℝ) (hn : ∀ᵐ x ∂D, 0 ≤ x)
    (a p : ℝ → ℝ) (ha : ∀ x : ℝ, 0 ≤ x → a x ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ x : ℝ, 0 ≤ x → p x ≤ x*a x)
    (hic : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → x*a y - p y ≤ x*a x - p x) :
    (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ scalarRevenue D := by
  have hmono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : a x ≤ a y ∧ p x ≤ p y := by
    have h1 := hic x hx y (hx.trans h)
    have h2 := hic y (hx.trans h) x hx
    have he : a x ≤ a y := by
      rcases h.eq_or_lt with rfl | ht
      · exact le_rfl
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ht); linarith
    exact ⟨he, by linarith [mul_le_mul_of_nonneg_left he hx]⟩
  have aux (c : ℝ) (hc : 1 < c) : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤
      ENNReal.ofReal c * scalarRevenue D := by
    have hc0 : 0 < c := by linarith
    let R := ENNReal.ofReal c * scalarRevenue D
    have nonneg (q : Grid) : (0:ℝ) ≤ q.val := by exact_mod_cast q.property
    have bound (U : Finset Grid) (b : ℝ) (hb : 0 ≤ b) (hu : ∀ q ∈ U, a q.val ≤ b) :
        (∫⁻ x, gridMax p c U x ∂D) ≤ ENNReal.ofReal b * R := by
      induction U using Finset.induction_on_max generalizing b with
      | empty => simp [gridMax]
      | insert u U hlt ih =>
        have hu0 := nonneg u
        have hm (q : Grid) (hq : q ∈ U) : (q.val:ℝ) < u.val := by exact_mod_cast (hlt q hq : q.val < u.val)
        have pre : ∃ z : ℝ, 0 ≤ z ∧ z ≤ a u.val ∧ (∀ q ∈ U, a q.val ≤ z) ∧
            ∀ x ∈ Set.Ici ((u.val:ℝ)/c), ENNReal.ofReal (p u.val) ≤ gridMax p c U x +
              ENNReal.ofReal ((u.val:ℝ) * (a u.val - z)) := by
          by_cases he : U.Nonempty
          · obtain ⟨q,hq,hqmax⟩ := U.exists_max_image (fun q => a q.val) he
            refine ⟨a q.val,(ha _ (nonneg q)).1,(hmono (nonneg q) (hm q hq).le).1,hqmax,?_⟩
            intro x hx
            have hs : ENNReal.ofReal (p q.val) ≤ gridMax p c U x := by
              apply le_trans _ (Finset.le_sup (f := fun i => priceStep p c i x) hq)
              rw [priceStep,Set.indicator_of_mem (show x ∈ Set.Ici ((q.val:ℝ)/c) from
                (div_le_div_of_nonneg_right (hm q hq).le hc0.le).trans hx)]
            exact le_trans (ENNReal.ofReal_le_ofReal (show p u.val ≤ p q.val +
              (u.val:ℝ) * (a u.val - a q.val) by linarith [hic _ hu0 _ (nonneg q)]))
              (ENNReal.ofReal_add_le.trans (add_le_add hs le_rfl))
          · rw [Finset.not_nonempty_iff_eq_empty.mp he]
            refine ⟨0,le_rfl,(ha _ hu0).1,by simp,fun x _ => ?_⟩
            rw [sub_zero]
            exact le_add_left (ENNReal.ofReal_le_ofReal (hir _ hu0))
        obtain ⟨z,hz,hza,hzu,hp⟩ := pre
        let r := (u.val:ℝ)/c
        let d := a u.val-z
        have hd : 0 ≤ d := sub_nonneg.mpr hza
        let val := ENNReal.ofReal ((u.val:ℝ) * d)
        have hstep : (∫⁻ x, gridMax p c (insert u U) x ∂D) ≤
            ∫⁻ x, gridMax p c U x + (Set.Ici r).indicator (fun _ => val) x ∂D := by
          apply lintegral_mono
          intro x
          simp only [gridMax,Finset.sup_insert]
          refine sup_le ?_ (le_add_right le_rfl)
          by_cases hx : x ∈ Set.Ici r
          · rw [priceStep,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
            exact hp x hx
          · rw [priceStep,Set.indicator_of_notMem hx]; exact bot_le
        rw [lintegral_add_left (grid_meas p c U),lintegral_indicator_const measurableSet_Ici] at hstep
        have hinc : val * D (Set.Ici r) ≤ ENNReal.ofReal d * R := by
          have hid : (u.val:ℝ) * d = d * (c*r) := by unfold r; field_simp
          unfold val R
          rw [hid, ENNReal.ofReal_mul hd, ENNReal.ofReal_mul hc0.le, mul_assoc, mul_assoc]
          apply mul_le_mul_right; apply mul_le_mul_right
          exact le_iSup_of_le r (le_iSup_of_le (div_nonneg hu0 hc0.le) le_rfl)
        refine hstep.trans ((add_le_add (ih z hz hzu) hinc).trans ?_)
        rw [← add_mul,← ENNReal.ofReal_add hz hd]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold d; linarith [hu u (Finset.mem_insert_self _ _)])) _
    have hdom : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ ∫⁻ x, ⨆ U : Finset Grid, gridMax p c U x ∂D := by
      apply lintegral_mono_ae
      filter_upwards [hn] with x hx
      rcases hx.eq_or_lt with h | h
      · subst x
        rw [ENNReal.ofReal_of_nonpos (by simpa using hir 0 le_rfl)]; exact bot_le
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x*c by nlinarith)
      let t : Grid := ⟨q, by exact_mod_cast (h.trans hq).le⟩
      refine le_iSup_of_le ({t} : Finset Grid) ?_
      rw [gridMax,Finset.sup_singleton,priceStep,Set.indicator_of_mem
        (show x ∈ Set.Ici ((t.val:ℝ)/c) from (div_le_iff₀ hc0).mpr hq'.le)]
      exact ENNReal.ofReal_le_ofReal (hmono h.le hq.le).2
    have hdir : Directed (· ≤ ·) (gridMax p c) := fun U V => ⟨U ∪ V,
      fun x => Finset.sup_mono Finset.subset_union_left,fun x => Finset.sup_mono Finset.subset_union_right⟩
    rw [lintegral_iSup_directed (fun U => (grid_meas p c U).aemeasurable) hdir] at hdom
    exact hdom.trans (iSup_le fun U => by simpa [R] using bound U 1 zero_le_one (fun q _ => (ha _ (nonneg q)).2))
  have hlim : Tendsto ENNReal.ofReal (𝓝[>] (1:ℝ)) (𝓝 1) := by
    simpa using (ENNReal.continuous_ofReal.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
  have h := ENNReal.Tendsto.mul_const (b:=scalarRevenue D) hlim (.inl one_ne_zero)
  rw [one_mul] at h
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact aux c hc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma resample (W : Marginals ι) (hW : ProbabilityMarginals W) (i : ι) :
    MeasurePreserving (fun p : Values ι × ℝ => Function.update p.1 i p.2)
      ((Measure.pi W).prod (W i)) (Measure.pi W) := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW
  have hm : Measurable (fun p : Values ι × ℝ => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i <;> simp [Function.update_apply,h] <;> fun_prop
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro A hA
  let B (j : ι) := if j = i then Set.univ else A j
  have he : (fun p : Values ι × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi A =
      (Set.univ.pi B) ×ˢ (A i) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases hj : j = i
      · simp [B,hj]
      simpa [B,hj,Function.update_of_ne hj] using h j
    · rintro ⟨h,h'⟩ j
      by_cases hj : j = i
      · subst j; simpa using h'
      simpa [B,hj,Function.update_of_ne hj] using h j
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun j _ => hA j)), he,
    Measure.prod_prod,Measure.pi_pi,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => W j (A j)) (Finset.mem_univ i),
    show W i (B i) = 1 by simp [B], mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [B,(Finset.mem_erase.mp hj).1]

private lemma nn_ae (W : Marginals ι) (hW : nonnegativeLaws W) :
    ∀ᵐ v ∂Measure.pi W, ∀ i, 0 ≤ v i := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  exact ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval W i).ae
    (show ∀ᵐ x ∂W i, 0 ≤ x by simpa [ae_iff,Set.Iio] using hW.2 i)

private def clipped (v : Values ι) : Values ι := fun j => max (v j) 0

private lemma clip_eq {v : Values ι} (hv : ∀ j, 0 ≤ v j) : clipped v = v :=
  funext fun j => max_eq_left (hv j)

private def netCharge (m : DirectMechanism ι) (i : ι) (v : Values ι) : ℝ :=
  m.price (clipped v) - ∑ j ∈ Finset.univ.erase i, v j * m.allocation (clipped v) j

private lemma residual_meas (i : ι) (m : DirectMechanism ι)
    (hm : ClassicalOn {v | ∀ j, 0 ≤ v j} m) :
    Measurable (fun v : Values ι => ENNReal.ofReal (netCharge m i v)) := by
  have hg : Measurable (fun v : Values ι => ENNReal.ofReal (netCharge m i v)) := by
    have hc : Measurable (fun v : Values ι => (⟨clipped v,fun j => le_max_right _ _⟩ :
        {v : Values ι | ∀ j, 0 ≤ v j})) := by
      apply Measurable.subtype_mk
      exact measurable_pi_lambda _ fun j => (measurable_pi_apply _).max measurable_const
    have hp : Measurable (fun v => m.price (clipped v)) := hm.1.2.1.comp hc
    have ha : Measurable (fun v => m.allocation (clipped v)) := hm.1.1.comp hc
    exact (hp.sub (Finset.measurable_fun_sum _ (fun j _ => (measurable_pi_apply j).mul
      ((measurable_pi_apply j).comp ha)))).ennreal_ofReal
  exact hg

private lemma residual_bound (W : Marginals ι) (hW : nonnegativeLaws W) (i : ι)
    (m : DirectMechanism ι) (hm : ClassicalOn {v | ∀ j, 0 ≤ v j} m) :
    (∫⁻ v, ENNReal.ofReal (netCharge m i v) ∂Measure.pi W) ≤ scalarRevenue (W i) := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  have hg := residual_meas i m hm
  rw [← (resample W hW.1 i).lintegral_comp hg]
  apply le_trans (lintegral_prod_le _)
  apply le_trans (b := ∫⁻ _v, scalarRevenue (W i) ∂Measure.pi W)
  · apply lintegral_mono_ae
    filter_upwards [nn_ae W hW] with v hv
    let V := Function.update v i
    let a (x : ℝ) := m.allocation (V x) i
    let p (x : ℝ) := netCharge m i (V x)
    have hV (x : ℝ) (hx : 0 ≤ x) : ∀ j, 0 ≤ V x j := by
      intro j
      by_cases he : j = i
      · simpa [V,he] using hx
      simpa [V,he] using hv j
    have heq (x y : ℝ) (hy : 0 ≤ y) : x*a y - p y = dot (V x) (m.allocation (V y)) - m.price (V y) := by
      rw [dot, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), show V x i = x from Function.update_self _ _ _]
      have h : (∑ j ∈ Finset.univ.erase i, V x j * m.allocation (V y) j) =
          ∑ j ∈ Finset.univ.erase i, V y j * m.allocation (V y) j := by
        exact Finset.sum_congr rfl fun j hj => by simp [V,(Finset.mem_erase.mp hj).1]
      rw [h]
      unfold a p netCharge
      rw [clip_eq (hV y hy)]; ring
    refine one_good (W i) (by simpa [ae_iff, Set.Iio] using hW.2 i) a p
      (fun x hx => (hm.1.2.2 _ (hV x hx)).2 i) ?_ ?_
    · intro x hx
      exact sub_nonneg.mp ((heq x x hx).symm ▸ hm.2.2 _ (hV x hx))
    · intro x hx y hy
      rw [heq x y hy,heq x x hx]
      exact hm.2.1 _ (hV x hx) _ (hV y hy)
  rw [lintegral_const,measure_univ,mul_one]

private def secondary (i : ι) (t : ℝ) (v : Values ι) : ℝ≥0∞ := by
  classical
  exact if t < v i ∧ ∃ j, j ≠ i ∧ v i ≤ v j then ENNReal.ofReal (v i) else 0

private lemma secondary_meas (i : ι) (t : ℝ) : Measurable (secondary i t) := by
  classical
  have hm : Measurable (secondary i t) := by
    unfold secondary
    apply Measurable.ite _ (by fun_prop) measurable_const
    have hex : MeasurableSet {v : Values ι | ∃ j, j ≠ i ∧ v i ≤ v j} := by
      rw [Set.setOf_exists]
      refine MeasurableSet.iUnion fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      simpa [hj] using measurableSet_le (measurable_pi_apply (X := fun _ : ι => ℝ) i) (measurable_pi_apply j)
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter hex
  exact hm

private lemma secondary_bound (W : Marginals ι) (hW : nonnegativeLaws W) (i : ι)
    (t : ℝ) (ht : 0 < t) : (∫⁻ v, secondary i t v ∂Measure.pi W) ≤
    tailProbability (W i) t * ∑ j, scalarRevenue (W j) := by
  classical
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  have hm := secondary_meas i t
  have he := (resample W hW.1 i).comp (Measure.measurePreserving_swap
    (μ:=W i) (ν:=Measure.pi W))
  rw [← he.lintegral_comp hm,tailProbability,mul_comm,← lintegral_indicator_const measurableSet_Ioi]
  apply le_trans (lintegral_prod_le _)
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Set.Ioi t
  case neg =>
    have ht' : ¬ t < x := hx
    simp [secondary,ht',Function.comp_def]
  rw [Set.indicator_of_mem hx]
  let f (j : ι) (v : Values ι) := (Set.Ici x).indicator (fun _ => ENNReal.ofReal x) (v j)
  have hf (j : ι) : Measurable (f j) := (measurable_const.indicator measurableSet_Ici).comp (measurable_pi_apply j)
  apply le_trans (b := ∫⁻ v, ∑ j, f j v ∂Measure.pi W)
  · apply lintegral_mono
    intro v
    change secondary i t (Function.update v i x) ≤ _
    rw [secondary]
    split_ifs with h
    · obtain ⟨j,hj,hjx⟩ := h.2
      rw [Function.update_self,Function.update_of_ne hj] at hjx
      apply le_trans _ (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ j))
      unfold f
      rw [Function.update_self,Set.indicator_of_mem (show v j ∈ Set.Ici x from hjx)]
    exact bot_le
  rw [lintegral_finsetSum _ (f:=f) (fun j _ => hf j)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp : (∫⁻ v, f j v ∂Measure.pi W) = ENNReal.ofReal x * W j (Set.Ici x) :=
    ((measurePreserving_eval W j).lintegral_comp (measurable_const.indicator measurableSet_Ici)).trans
      (lintegral_indicator_const measurableSet_Ici _)
  rw [hp]
  exact le_iSup_of_le x (le_iSup_of_le (ht.trans hx).le le_rfl)

private def corePart (t : ℝ) (x : ℝ) := ENNReal.ofReal (if x ≤ t then x else 0)

private lemma pay_bound (m : DirectMechanism ι) (hm : ClassicalOn {v | ∀ j, 0 ≤ v j} m)
    (v : Values ι) (hv : ∀ i, 0 ≤ v i) (t : ℝ) :
    ENNReal.ofReal (m.price v) ≤ (∑ i, ENNReal.ofReal (netCharge m i v)) +
      ((∑ i, corePart t (v i)) + ∑ i, secondary i t v) := by
  classical
  by_cases hn : Nonempty ι
  case neg =>
    have : IsEmpty ι := not_nonempty_iff.mp hn
    have h := hm.2.2 _ hv
    simp [dot] at h
    rw [ENNReal.ofReal_of_nonpos h]; exact bot_le
  obtain ⟨i,_,hmax⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  have hcost : m.price v ≤ netCharge m i v + ∑ j ∈ Finset.univ.erase i, v j := by
    rw [netCharge,clip_eq hv]
    have hle : (∑ j ∈ Finset.univ.erase i, v j * m.allocation v j) ≤ ∑ j ∈ Finset.univ.erase i, v j :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hv j) ((hm.1.2.2 _ hv).2 j).2
    linarith
  refine (ENNReal.ofReal_le_ofReal hcost).trans (ENNReal.ofReal_add_le.trans (add_le_add
    (Finset.single_le_sum (f := fun j => ENNReal.ofReal (netCharge m j v)) (fun _ _ => bot_le) (Finset.mem_univ i)) ?_))
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hv j),← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.erase_subset i _))
  refine Finset.sum_le_sum fun j hj => ?_
  rcases le_or_gt (v j) t with h | h
  · exact le_add_right (by simp [corePart,h])
  · exact le_add_left (by rw [secondary, if_pos ⟨h,i,(Finset.mem_erase.mp hj).1.symm,hmax j (Finset.mem_univ _)⟩])

private lemma core_upper (W : Marginals ι) (hW : nonnegativeLaws W) (t : ℝ) (ht : 0 < t) :
    optClassical (productLaw W) ≤
      (∑ i, coreMean (W i) t) + (1 + ∑ i, tailProbability (W i) t) * ∑ i, scalarRevenue (W i) := by
  have : ∀ j, IsProbabilityMeasure (W j) := hW.1
  refine iSup_le fun m => iSup_le fun hm => ?_
  let A (i : ι) (v : Values ι) := ENNReal.ofReal (netCharge m i v)
  let B (i : ι) (v : Values ι) := corePart t (v i)
  have ha (i : ι) : Measurable (A i) := residual_meas i m hm
  have hc : Measurable (corePart t) :=
    (Measurable.ite measurableSet_Iic measurable_id measurable_const).ennreal_ofReal
  have hb (i : ι) : Measurable (B i) := hc.comp (measurable_pi_apply i)
  have hle : revenue (productLaw W) m ≤ ∫⁻ v, (∑ i, A i v) +
      ((∑ i, B i v) + ∑ i, secondary i t v) ∂Measure.pi W :=
    lintegral_mono_ae ((nn_ae W hW).mono fun v hv => pay_bound m hm v hv t)
  rw [lintegral_add_left (Finset.measurable_fun_sum _ (fun i _ => ha i)),
    lintegral_add_left (Finset.measurable_fun_sum _ (fun i _ => hb i)),
    lintegral_finsetSum _ (f:=A) (fun i _ => ha i), lintegral_finsetSum _ (f:=B) (fun i _ => hb i),
    lintegral_finsetSum _ (f:=fun i => secondary i t) (fun i _ => secondary_meas i t)] at hle
  rw [add_mul,one_mul, add_left_comm, Finset.sum_mul]
  exact hle.trans (add_le_add (Finset.sum_le_sum fun i _ => residual_bound W hW i m hm)
    (add_le_add (Finset.sum_le_sum fun i _ => ((measurePreserving_eval W i).lintegral_comp hc).le)
      (Finset.sum_le_sum fun i _ => secondary_bound W hW i t ht)))

private lemma side_controls (F : Marginals ι) (hF : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0) :
    nonnegativeLaws (fun i : S => positiveBranch (F i)) ∧
    nonnegativeLaws (fun i : (Finset.univ \ S : Finset ι) => negativeBranch (F i)) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  unfold signWeight at hs
  have hw := Finset.prod_ne_zero_iff.mp hs
  have pos (i : S) : F i (Set.Ioi 0) ≠ 0 := by simpa [i.property] using hw i.val (Finset.mem_univ _)
  have neg (i : (Finset.univ \ S : Finset ι)) : F i (Set.Iio 0) ≠ 0 := by
    simpa [(Finset.mem_sdiff.mp i.property).2] using hw i.val (Finset.mem_univ _)
  refine ⟨⟨fun i => probability_cond (pos i), ?_⟩,⟨?_, ?_⟩⟩
  · intro i
    have he : Set.Iio (0:ℝ) ∩ Set.Ioi 0 = ∅ := by ext; simp; grind
    change positiveBranch (F i) (Set.Iio 0) = 0
    rw [positiveBranch,conditionalLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Iio,he]
    simp
  · intro i
    have := probability_cond (neg i)
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  · intro i
    have he : Set.Ioi (0:ℝ) ∩ Set.Iio 0 = ∅ := by ext; simp; grind
    change negativeBranch (F i) (Set.Iio 0) = 0
    rw [negativeBranch,Measure.map_apply (by fun_prop) measurableSet_Iio,
      show (fun x : ℝ => -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext; simp,
      conditionalLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioi,he]
    simp

private lemma distribute {x y a b u v A B : ℝ≥0∞} (hx : x ≤ u + A*a) (hy : y ≤ v+B*b)
    (ha : 1 ≤ A) (hb : 1 ≤ B) :
    min x y ≤ u + A*min a v + A*B*min a b := by
  rcases le_total a v with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_add_right hx)
  rw [min_eq_right h]
  rcases le_total a b with he | he
  · rw [min_eq_left he]
    apply (min_le_left _ _).trans
    apply hx.trans
    exact add_le_add (le_add_right le_rfl) (mul_le_mul_left (show A ≤ A*B from (mul_one A).ge.trans (mul_le_mul_right hb A)) _)
  rw [min_eq_right he]
  apply (min_le_right _ _).trans
  apply hy.trans
  exact add_le_add (le_add_left (by simpa only [one_mul] using mul_le_mul_left ha _)) (mul_le_mul_left (by simpa only [one_mul] using mul_le_mul_left ha _) _)

private lemma conditional_control (F : Marginals ι) (hF : ProbabilityMarginals F)
    (Θ t : ℝ) (hΘ : 0 < Θ) (ht : 0 < t) (S : Finset ι) (hS : signWeight F S ≠ 0) :
    min (positiveClassical F S) (negativeClassical F S) ≤
      uPlus F Θ S + (1 + tailsPlus F Θ S) * phiMinus F t S +
      (1 + tailsPlus F Θ S) * (1 + tailsMinus F t S) * phi F S := by
  obtain ⟨hp,hn⟩ := side_controls F hF S hS
  have p := core_upper _ hp Θ hΘ
  have n := core_upper _ hn t ht
  unfold uPlus tailsPlus tailsMinus phiMinus phi aBar bBar uMinus positiveClassical negativeClassical
  simp only [branchRevenue, Bool.false_eq_true, ↓reduceIte]
  have sumU (T : Finset ι) (f : ι → ℝ≥0∞) : (∑ i ∈ T, f i) = ∑ i : T, f i :=
    Finset.sum_subtype T (p:=fun i => i ∈ T) (by simp) f
  rw [sumU S,sumU S,sumU S, sumU (Finset.univ \ S),sumU (Finset.univ \ S),sumU (Finset.univ \ S)]
  exact distribute p n (le_add_right le_rfl) (le_add_right le_rfl)


end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def wt (a : ι → ℝ) (S : Finset ι) := ∏ i, if i ∈ S then a i else 1-a i

private lemma wt_nonneg {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) :
    0 ≤ wt a S := Finset.prod_nonneg fun i _ => by
  split
  · exact (ha i).1
  · exact sub_nonneg.mpr (ha i).2

private lemma cube_eq (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a F = ∑ S, wt a S * F S := by
  rw [cubeExpectation, Finset.powerset_univ]; rfl

private lemma cube_one (a : ι → ℝ) : cubeExpectation a (fun _ => 1) = 1 := by
  have h : (∏ i, (a i + (1-a i))) = 1 := by simp
  rw [Finset.prod_add] at h
  rw [cubeExpectation]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_one, Finset.prod_ite]
  have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [h1, h2]

private lemma split_cube (a : ι → ℝ) (F : Finset ι → ℝ) (i : ι) :
    cubeExpectation a F = ∑ S : Finset ι with i ∉ S,
      (∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j) *
        (a i * F (insert i S) + (1 - a i) * F S) := by
  rw [cube_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun S => i ∈ S)]
  have eq : (∑ S : Finset ι with i ∈ S, wt a S * F S) =
      ∑ S : Finset ι with i ∉ S, wt a (insert i S) * F (insert i S) := by
    refine Finset.sum_bij' (fun S _ => S.erase i) (fun S _ => insert i S)
      (by simp) (by simp) ?_ ?_ ?_
    · exact fun S hS => Finset.insert_erase (Finset.mem_filter.mp hS).2
    · exact fun S hS => Finset.erase_insert (Finset.mem_filter.mp hS).2
    · intro S hS
      rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
  rw [eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hnot := (Finset.mem_filter.mp hS).2
  unfold wt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul (Finset.univ : Finset ι) (fun j => if j ∈ S then a j else 1 - a j)
      (Finset.mem_univ i), if_pos (Finset.mem_insert_self _ _), if_neg hnot]
  have he : (∏ j ∈ Finset.univ.erase i, if j ∈ insert i S then a j else 1 - a j) =
      ∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  ring

private lemma complement_cube (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation (fun i => 1 - a i) (fun S => F Sᶜ) = cubeExpectation a F := by
  rw [cube_eq, cube_eq]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro S _
  congr 1
  unfold wt
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

private lemma sum_drop (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) (S : Finset ι)
    (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ S, b i * (φ S - φ (S.erase i))) ≤ φ S := by
  have telescope (T : Finset ι) (ht : T ⊆ S) :
      (∑ i ∈ T, (φ S - φ (S.erase i))) ≤ φ S - φ (S \ T) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have hsub := Finset.insert_subset_iff.mp ht
      have hu : S.erase i ∪ (S \ T) = S := by
        ext j
        by_cases hji : j = i
        · simp [hji, hi]
        · simp [hji]; tauto
      have hn : S.erase i ∩ (S \ T) = S \ insert i T := by
        ext j; simp; tauto
      have h := hs (S.erase i) (S \ T)
      rw [hu, hn] at h
      rw [Finset.sum_insert hi]
      linarith [ih hsub.2]
  let T := S.filter fun i => φ (S.erase i) ≤ φ S
  have ht : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∑ i ∈ T, (φ S - φ (S.erase i)) := by
      unfold T
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact mul_le_of_le_one_left (sub_nonneg.mpr h) (hb i).2
      · exact mul_nonpos_of_nonneg_of_nonpos (hb i).1 (sub_nonpos.mpr (le_of_not_ge h))
    _ ≤ φ S := (telescope T ht).trans (sub_le_self _ (hφ _))

private lemma covariance (a w : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a (fun S => countPositive w S * F S) =
      (∑ i, w i * a i) * cubeExpectation a F +
      cubeExpectation a (fun S => ∑ i ∈ S, w i * (1-a i) * (F S - F (S.erase i))) := by
  have expand (G : Finset ι → ι → ℝ) :
      cubeExpectation a (fun S => ∑ i ∈ S, G S i) =
        ∑ i, cubeExpectation a (fun S => if i ∈ S then G S i else 0) := by
    simp only [cube_eq]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Finset ι)))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [countPositive, Finset.sum_mul]
  rw [expand (fun S i => w i * F S), expand (fun S i => w i * (1-a i) * (F S - F (S.erase i))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_cube _ _ i, split_cube a F i, split_cube _ _ i, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h := (Finset.mem_filter.mp hS).2
  simp only [Finset.mem_insert_self, ↓reduceIte, if_neg h, Finset.erase_insert h]
  ring

private lemma positive_mean (a w : ι → ℝ) :
    cubeExpectation a (countPositive w) = ∑ i, w i * a i := by
  have hz : cubeExpectation a (fun _ => 0) = 0 := by simp [cubeExpectation]
  simpa [cube_one, hz] using covariance a w (fun _ => 1)

private lemma count_bound (a w : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ)
    (C : Finset ι → ℝ) (hC : ∀ S, 0 ≤ C S) (hanti : Antitone C) :
    cubeExpectation a (fun S => (1 + countPositive w S) * C S * φ S) ≤
      (cubeExpectation a (countPositive w) + 2) * cubeExpectation a (fun S => C S * φ S) := by
  let F (S : Finset ι) := C S * φ S
  let b (i : ι) := w i * (1-a i)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by
    have h := sub_nonneg.mpr (ha i).2
    exact ⟨mul_nonneg (hw i).1 h, (mul_le_of_le_one_right (hw i).1
      (sub_le_self _ (ha i).1)).trans (hw i).2⟩
  have point (S : Finset ι) : (∑ i ∈ S, b i * (F S - F (S.erase i))) ≤ F S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_drop φ hφ hs S b hb) (hC S))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (C S)]
    apply mul_le_mul_of_nonneg_left _ (hb i).1
    unfold F
    rw [mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hanti (Finset.erase_subset _ _)) (hφ _)) _
  have err : cubeExpectation a (fun S => ∑ i ∈ S, b i * (F S - F (S.erase i))) ≤
      cubeExpectation a F := by
    rw [cube_eq, cube_eq]
    exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (point S) (wt_nonneg ha S)
  have expand : cubeExpectation a (fun S => (1 + countPositive w S) * C S * φ S) =
      cubeExpectation a F + cubeExpectation a (fun S => countPositive w S * F S) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by unfold F; ring
  rw [expand, covariance, positive_mean]
  change _ ≤ _ * cubeExpectation a F
  unfold b at err
  linarith

private lemma count_one (a w : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) :
    cubeExpectation a (fun S => (1 + countPositive w S) * φ S) ≤
      (cubeExpectation a (countPositive w) + 2) * cubeExpectation a φ := by
  simpa using count_bound a w ha hw φ hφ hs (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl)

private lemma weighted_rules {Q : ℕ} (α w w' : Fin Q → ℝ)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hw' : ∀ i, w' i ∈ Set.Icc (0 : ℝ) 1)
    (φ : Finset (Fin Q) → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) :
    cubeExpectation α (fun S => (1 + countPositive w S) * φ S) ≤
      (cubeExpectation α (countPositive w) + 2) * cubeExpectation α φ ∧
    cubeExpectation α (fun S => (1 + countPositive w S) * (1 + countNegative w' S) * φ S) ≤
      (cubeExpectation α (countPositive w) + 2) * (cubeExpectation α (countNegative w') + 2) * cubeExpectation α φ := by
  refine ⟨count_one α w hα hw φ hφ hs, ?_⟩
  let C (S : Finset (Fin Q)) := 1 + countNegative w' S
  have hc (S : Finset (Fin Q)) : 0 ≤ C S :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hw' i).1)
  have hm : Antitone C := by
    intro S T h
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h) (fun i _ _ => (hw' i).1))
  refine le_trans (count_bound α w hα hw φ hφ hs C hc hm) ?_
  rw [mul_assoc]
  have hcnt : 0 ≤ cubeExpectation α (countPositive w) := by
    rw [positive_mean]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (hα i).1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← complement_cube α (fun S => C S * φ S), ← complement_cube α (countNegative w'),
    ← complement_cube α φ]
  have hsub : NonmonotoneSubmod.Shared.Submodular (fun S => φ Sᶜ) := by
    intro S T
    simpa [Finset.compl_union, Finset.compl_inter, add_comm] using hs Sᶜ Tᶜ
  have hα' (i : Fin Q) : 1 - α i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hα i).2, sub_le_self _ (hα i).1⟩
  simp only [C, countNegative, ← Finset.compl_eq_univ_sdiff, compl_compl]
  exact count_one _ w' hα' hw' (fun S => φ Sᶜ) (fun _ => hφ _) hsub


end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma branch_data (D : Measure ℝ) (hD : D = 0 ∨ (IsProbabilityMeasure D ∧ FiniteMonopolyPrice D))
    {t : ℝ} (ht : 0 < t) :
    scalarRevenue D ≠ ∞ ∧ coreMean D t ≠ ∞ ∧ tailProbability D t ≤ 1 := by
  rcases hD with rfl | ⟨hp,hf⟩
  · simp [scalarRevenue,coreMean,tailProbability]
  obtain ⟨p,_,he⟩ := hf
  refine ⟨by rw [he]; finiteness, ?_, prob_le_one⟩
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=t)) (lintegral_le_const ?_)
  exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (by split; assumption; exact ht.le)

private lemma data_scope {F : Marginals ι} (hf : BranchScope F) (i : ι) :
    (positiveBranch (F i) = 0 ∨ (IsProbabilityMeasure (positiveBranch (F i)) ∧
      FiniteMonopolyPrice (positiveBranch (F i)))) ∧
    (negativeBranch (F i) = 0 ∨ (IsProbabilityMeasure (negativeBranch (F i)) ∧
      FiniteMonopolyPrice (negativeBranch (F i)))) := by
  have := hf.1 i
  constructor
  · by_cases hi : F i (Set.Ioi 0) = 0
    · left; simp [positiveBranch,conditionalLaw,Measure.restrict_eq_zero.mpr hi]
    exact Or.inr ⟨probability_cond hi,(hf.2.2 i).1 hi⟩
  by_cases hi : F i (Set.Iio 0) = 0
  · left; simp [negativeBranch,conditionalLaw,Measure.restrict_eq_zero.mpr hi]
  have := probability_cond hi
  exact Or.inr ⟨Measure.isProbabilityMeasure_map (by fun_prop),(hf.2.2 i).2 hi⟩

private def signP (F : Marginals ι) (i : ι) := (F i).real (Set.Ioi 0)

private lemma signP_mem {F : Marginals ι} (hF : ProbabilityMarginals F) (i : ι) :
    signP F i ∈ Set.Icc (0:ℝ) 1 := by
  have := hF i
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

private lemma sign_real {F : Marginals ι} (hF : BranchScope F) (S : Finset ι) :
    signWeight F S = ENNReal.ofReal (wt (signP F) S) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  have he (i : ι) : 1 - signP F i = (F i).real (Set.Iio 0) := by
    have h := measureReal_compl (μ := F i) (measurableSet_Ioi (a := (0:ℝ)))
    rw [Set.compl_Ioi, show Set.Iic (0:ℝ) = Set.Iio 0 ∪ {0} by ext; simp [le_iff_lt_or_eq],
      measureReal_union (by simp [Set.disjoint_left]; intro a h; exact h.ne) (measurableSet_singleton _)] at h
    simpa [measureReal_def,hF.2.1 i,signP] using h.symm
  rw [← ENNReal.ofReal_toReal (show signWeight F S ≠ ∞ from by
    rw [← mass_orth F hF.1]; have : IsProbabilityMeasure (productLaw F) := by unfold productLaw; infer_instance
    exact measure_ne_top _ _)]
  congr 1
  rw [signWeight, ENNReal.toReal_prod,wt]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; exact (he i).symm

private lemma sign_lift {F : Marginals ι} (hF : BranchScope F) (z : Finset ι → ℝ≥0∞)
    (f : Finset ι → ℝ) (hn : ∀ S, 0 ≤ f S) (hz : ∀ S, z S = ENNReal.ofReal (f S)) :
    signExpectation F z = ENNReal.ofReal (cubeExpectation (signP F) f) := by
  have hp := signP_mem hF.1
  rw [signExpectation, Finset.powerset_univ,cube_eq,ENNReal.ofReal_sum_of_nonneg
    (fun S _ => mul_nonneg (wt_nonneg hp S) (hn S))]
  exact Finset.sum_congr rfl fun S _ => by
    rw [sign_real hF S,hz,ENNReal.ofReal_mul (wt_nonneg hp S)]

private lemma submod_min (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    NonmonotoneSubmod.Shared.Submodular (fun S => min (countPositive x S) (countNegative y S)) := by
  let X := countPositive x
  let Y := countNegative y
  have hm : Monotone X := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hx i)
  have hn : Antitone Y := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h) (fun i _ _ => hy i)
  intro S T
  have ha : X (S ∪ T) + X (S ∩ T) = X S + X T := Finset.sum_union_inter
  have hb : Y (S ∪ T) + Y (S ∩ T) = Y S + Y T := by
    simp only [Y,countNegative,← Finset.compl_eq_univ_sdiff,Finset.compl_union,Finset.compl_inter]
    rw [add_comm, Finset.sum_union_inter]
  change min (X (S ∪ T)) (Y (S ∪ T)) + min (X (S ∩ T)) (Y (S ∩ T)) ≤ min (X S) (Y S) + min (X T) (Y T)
  rcases le_total (X S) (Y S) with hs | hs <;> rcases le_total (X T) (Y T) with ht | ht
  · rw [min_eq_left hs,min_eq_left ht]; exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ha.le
  · rw [min_eq_left hs,min_eq_right ht,add_comm (X S)]
    exact add_le_add ((min_le_right _ _).trans (hn Finset.subset_union_right))
      ((min_le_left _ _).trans (hm Finset.inter_subset_left))
  · rw [min_eq_right hs,min_eq_left ht]
    exact add_le_add ((min_le_right _ _).trans (hn Finset.subset_union_left))
      ((min_le_left _ _).trans (hm Finset.inter_subset_right))
  · rw [min_eq_right hs,min_eq_right ht]; exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hb.le

private lemma lift_sum (x : ι → ℝ≥0∞) (hx : ∀ i, x i ≠ ∞) (S : Finset ι) :
    ∑ i ∈ S, x i = ENNReal.ofReal (∑ i ∈ S, (x i).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hx i)).symm

private lemma lift_min (x y : ι → ℝ≥0∞) (hx : ∀ i, x i ≠ ∞) (hy : ∀ i, y i ≠ ∞) (S : Finset ι) :
    min (∑ i ∈ S,x i) (∑ i ∈ Finset.univ \ S,y i) = ENNReal.ofReal
      (min (countPositive (fun i => (x i).toReal) S) (countNegative (fun i => (y i).toReal) S)) := by
  rw [lift_sum x hx, lift_sum y hy, ENNReal.ofReal_min]; rfl

private lemma weighted_sign {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F)
    (w v x y : Fin Q → ℝ≥0∞) (hw : ∀ i, w i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hx : ∀ i, x i ≠ ∞) (hy : ∀ i, y i ≠ ∞) :
    let A := fun S : Finset (Fin Q) => ∑ i ∈ S,w i
    let B := fun S : Finset (Fin Q) => ∑ i ∈ Finset.univ \ S,v i
    let P := fun S : Finset (Fin Q) => min (∑ i ∈ S,x i) (∑ i ∈ Finset.univ \ S,y i)
    signExpectation F (fun S => (1+A S)*P S) ≤ (signExpectation F A+2)*signExpectation F P ∧
    signExpectation F (fun S => (1+A S)*(1+B S)*P S) ≤
      (signExpectation F A+2)*(signExpectation F B+2)*signExpectation F P := by
  intro A B P
  let r (f : Fin Q → ℝ≥0∞) (i : Fin Q) := (f i).toReal
  let a := countPositive (r w)
  let b := countNegative (r v)
  let p := fun S => min (countPositive (r x) S) (countNegative (r y) S)
  have rn (f : Fin Q → ℝ≥0∞) (i : Fin Q) : 0 ≤ r f i := ENNReal.toReal_nonneg
  have rw1 (f : Fin Q → ℝ≥0∞) (h : ∀ i, f i ≤ 1) (i : Fin Q) : r f i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨rn f i, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h i)⟩
  have ha (S : Finset (Fin Q)) : 0 ≤ a S := Finset.sum_nonneg fun i _ => rn w i
  have hb (S : Finset (Fin Q)) : 0 ≤ b S := Finset.sum_nonneg fun i _ => rn v i
  have hp (S : Finset (Fin Q)) : 0 ≤ p S := le_min (Finset.sum_nonneg fun i _ => rn x i)
    (Finset.sum_nonneg fun i _ => rn y i)
  have ea (S : Finset (Fin Q)) : A S = ENNReal.ofReal (a S) :=
    lift_sum w (fun i => (hw i).trans_lt ENNReal.one_lt_top |>.ne) S
  have eb (S : Finset (Fin Q)) : B S = ENNReal.ofReal (b S) :=
    lift_sum v (fun i => (hv i).trans_lt ENNReal.one_lt_top |>.ne) _
  have ep (S : Finset (Fin Q)) : P S = ENNReal.ofReal (p S) := lift_min x y hx hy S
  have h₁ := sign_lift hF (fun S => (1+A S)*P S) (fun S => (1+a S)*p S)
    (fun S => mul_nonneg (add_nonneg zero_le_one (ha S)) (hp S)) (fun S => by
      rw [ea,ep,ENNReal.ofReal_mul' (hp S), ENNReal.ofReal_add zero_le_one (ha S), ENNReal.ofReal_one])
  have h₂ := sign_lift hF (fun S => (1+A S)*(1+B S)*P S) (fun S => (1+a S)*(1+b S)*p S)
    (fun S => mul_nonneg (mul_nonneg (add_nonneg zero_le_one (ha S)) (add_nonneg zero_le_one (hb S))) (hp S))
    (fun S => by rw [ea,eb,ep,ENNReal.ofReal_mul' (hp S), ENNReal.ofReal_mul (add_nonneg zero_le_one (ha S)),
      ENNReal.ofReal_add zero_le_one (ha S), ENNReal.ofReal_add zero_le_one (hb S), ENNReal.ofReal_one])
  obtain ⟨h1,h2⟩ := weighted_rules (signP F) (r w) (r v) (signP_mem hF.1) (rw1 w hw) (rw1 v hv)
    p hp (submod_min _ _ (rn x) (rn y))
  have hn (g : Finset (Fin Q) → ℝ) (hg : ∀ S, 0 ≤ g S) : 0 ≤ cubeExpectation (signP F) g := by
    rw [cube_eq]; exact Finset.sum_nonneg fun S _ => mul_nonneg (wt_nonneg (signP_mem hF.1) S) (hg S)
  rw [h₁,h₂,sign_lift hF A a ha ea,sign_lift hF B b hb eb,sign_lift hF P p hp ep]
  have hna := hn a ha
  have hnb := hn b hb
  have hnp := hn p hp
  change cubeExpectation (signP F) (fun S => (1+a S)*p S) ≤ (cubeExpectation (signP F) a+2)*cubeExpectation (signP F) p at h1
  change cubeExpectation (signP F) (fun S => (1+a S)*(1+b S)*p S) ≤
    (cubeExpectation (signP F) a+2)*(cubeExpectation (signP F) b+2)*cubeExpectation (signP F) p at h2
  constructor
  · apply le_trans (ENNReal.ofReal_le_ofReal h1)
    rw [ENNReal.ofReal_mul' hnp, ENNReal.ofReal_add hna (by norm_num)]; norm_num
  · apply le_trans (ENNReal.ofReal_le_ofReal h2)
    rw [ENNReal.ofReal_mul' hnp, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add hna (by norm_num), ENNReal.ofReal_add hnb (by norm_num)]
    norm_num

theorem solution {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F)
    (Θ t κ κB : ℝ) (hΘ : 0 < Θ) (ht : 0 < t)
    (hu : signExpectation F (uPlus F Θ) ≤ ENNReal.ofReal (κ * Θ))
    (ha : signExpectation F (tailsPlus F Θ) ≤ ENNReal.ofReal κ)
    (hφ : signExpectation F (phi F) ≤ 16 * benchmark (productLaw F))
    (hφm : signExpectation F (phiMinus F t) ≤ 35 * benchmark (productLaw F))
    (hb : signExpectation F (tailsMinus F t) ≤ ENNReal.ofReal κB)
    (hκ : 0 ≤ κ) (hκB : 0 ≤ κB) :
    optRel (productLaw F) ≤ ENNReal.ofReal (κ * Θ) +
      ENNReal.ofReal ((κ + 2) * (35 + 16 * (κB + 2))) * benchmark (productLaw F) := by
  have pos (i : Fin Q) := branch_data _ (data_scope hF i).1 hΘ
  have neg (i : Fin Q) := branch_data _ (data_scope hF i).2 ht
  let w (i : Fin Q) := tailProbability (positiveBranch (F i)) Θ
  let v (i : Fin Q) := tailProbability (negativeBranch (F i)) t
  let x (i : Fin Q) := scalarRevenue (positiveBranch (F i))
  let y (i : Fin Q) := scalarRevenue (negativeBranch (F i))
  let u (i : Fin Q) := coreMean (negativeBranch (F i)) t
  have hw (i : Fin Q) : w i ≤ 1 := (pos i).2.2
  have hv (i : Fin Q) : v i ≤ 1 := (neg i).2.2
  have hx (i : Fin Q) : x i ≠ ∞ := (pos i).1
  have hy (i : Fin Q) : y i ≠ ∞ := (neg i).1
  have hun (i : Fin Q) : u i ≠ ∞ := (neg i).2.1
  let A := tailsPlus F Θ
  let B := tailsMinus F t
  let M := phiMinus F t
  let P := phi F
  let R := benchmark (productLaw F)
  have hM : signExpectation F (fun S => (1+A S) * M S) ≤
      (signExpectation F A + 2)*signExpectation F M := (weighted_sign F hF w v x u hw hv hx hun).1
  have hP : signExpectation F (fun S => (1+A S)*(1+B S)*P S) ≤
      (signExpectation F A + 2)*(signExpectation F B + 2)*signExpectation F P :=
    (weighted_sign F hF w v x y hw hv hx hy).2
  have ha' : signExpectation F A + 2 ≤ ENNReal.ofReal (κ+2) := by
    rw [ENNReal.ofReal_add hκ (by norm_num)]; norm_num; exact ha
  have hb' : signExpectation F B + 2 ≤ ENNReal.ofReal (κB+2) := by
    rw [ENNReal.ofReal_add hκB (by norm_num)]; norm_num; exact hb
  refine le_trans (orth_relax F hF.1 hF.2.1).2.1 ?_
  calc
    _ ≤ signExpectation F (uPlus F Θ) + signExpectation F (fun S => (1+A S)*M S) +
          signExpectation F (fun S => (1+A S)*(1+B S)*P S) := by
      unfold signExpectation
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : signWeight F S = 0
      · simp [hS]
      rw [← mul_add,← mul_add]
      exact mul_le_mul_right (conditional_control F hF.1 Θ t hΘ ht S hS) _
    _ ≤ ENNReal.ofReal (κ*Θ) + ENNReal.ofReal (κ+2)*(35*R) +
          ENNReal.ofReal (κ+2)*ENNReal.ofReal (κB+2)*(16*R) :=
      add_le_add (add_le_add hu (hM.trans (mul_le_mul' ha' hφm)))
        (hP.trans (mul_le_mul' (mul_le_mul' ha' hb') hφ))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ κ+2), ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 35)
        (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]
      norm_num only [ENNReal.ofReal_ofNat]
      unfold R; ring
