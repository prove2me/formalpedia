-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.fixed_orthant_approximation
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:57.365055+00:00
-- url     : https://prove2.me/submissions/f7d77f07-70ee-46fc-b20b-bfa4e8fb9a9e

import Definitions.hex_50.hex_8f.Def_IndependentInfoPricing_Main_Supplement_Orthant

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement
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
variable {D : Measure ℝ} {f : ℝ → ℝ≥0∞}

private lemma support_eq (D : Measure ℝ) : lawSupport D = D.support := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    rw [Real.ball_eq_Ioo] at hsub
    exact (hx r hr).trans_le (measure_mono hsub)
  · intro hx r hr
    exact hx _ (Ioo_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r))

private lemma support_left (hD : MagnitudeScope D f) :
    ∃ l : ℝ, l ∈ lawSupport D ∧ 0 ≤ l ∧ (∀ x ∈ lawSupport D, l ≤ x) ∧ survival D l = 1 := by
  have := hD.2.1.1
  rw [support_eq]
  have hlo : (0 : ℝ) ∈ lowerBounds D.support := by
    intro x hx
    by_contra! h
    exact ((Measure.mem_support_iff_forall x).mp hx _ (Iio_mem_nhds h)).ne' hD.1
  have hne := Measure.nonempty_support (μ := D) (by intro h; simpa [h] using measure_univ (μ := D))
  have hb : BddBelow D.support := ⟨0, hlo⟩
  have hl := Measure.isClosed_support.csInf_mem hne hb
  refine ⟨_, hl, hlo hl, fun _ hx => csInf_le hb hx, ?_⟩
  have hp : D (Set.Ici (sInf D.support)) = 1 := by
    apply (prob_compl_eq_zero_iff measurableSet_Ici).mp
    exact measure_mono_null (Set.compl_subset_compl.mpr (fun _ hx => csInf_le hb hx))
      Measure.measure_compl_support
  rw [survival, hp, ENNReal.toReal_one]

private lemma inside_between (hD : MagnitudeScope D f) {x y z : ℝ}
    (hx : x ∈ lawSupport D) (hy : y ∈ lawSupport D) (hz : z ∈ Set.Ioo x y) :
    z ∈ interior (lawSupport D) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2)
    (hD.2.1.2.2.2.1.out hx hy))

private lemma inside_tail (hD : MagnitudeScope D f) {l x : ℝ} (hl : l ∈ lawSupport D)
    (hlx : l < x) (hx : 0 < survival D x) : x ∈ interior (lawSupport D) := by
  have : NullSingletonClass D := by rw [hD.2.1.2.2.1]; infer_instance
  have hp := (ENNReal.toReal_pos_iff.mp hx).1
  rw [← measure_congr (Ioi_ae_eq_Ici (μ := D))] at hp
  by_contra hn
  apply hp.ne'
  apply measure_mono_null _ (Measure.measure_compl_support (μ := D))
  intro y hy hys
  rw [← support_eq] at hys
  exact hn (inside_between hD hl hys ⟨hlx, hy⟩)

private lemma tail_anti (hD : MagnitudeScope D f) : Antitone (survival D) := by
  have := hD.2.1.1
  exact fun _ _ h => measureReal_mono (Set.Ici_subset_Ici.mpr h)

private lemma survival_calculus (hD : MagnitudeScope D f) :
    Continuous (survival D) ∧ ∀ x ∈ interior (lawSupport D),
      HasDerivAt (survival D) (-(f x).toReal) x := by
  have := hD.2.1.1
  obtain ⟨_, hm, he, _, _, hc⟩ := hD.2.1
  let g := fun t => (f t).toReal
  have hfin : (∫⁻ x, f x) ≠ ∞ := by
    have h : D Set.univ = 1 := measure_univ
    rw [he, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at h
    exact h ▸ ENNReal.one_ne_top
  have hg : Integrable g := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have tail (x : ℝ) : survival D x = ∫ t in Set.Ioi x, g t := by
    rw [← integral_Ici_eq_integral_Ioi, survival, he, withDensity_apply f measurableSet_Ici]
    exact (integral_toReal hm.aemeasurable (ae_restrict_of_ae (ae_lt_top hm hfin))).symm
  have diff (a b : ℝ) (hab : a ≤ b) : survival D a = (∫ t in a..b, g t) + survival D b := by
    rw [tail, tail, intervalIntegral.integral_of_le hab, ← setIntegral_union _ measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hab]
    exact Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy
  have form : survival D = fun x => survival D 0 - ∫ t in (0 : ℝ)..x, g t := by
    funext x
    rcases le_total 0 x with h | h
    · linarith [diff 0 x h]
    · rw [intervalIntegral.integral_symm]
      linarith [diff x 0 h]
  rw [form]
  refine ⟨continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ => hg.intervalIntegrable) _), ?_⟩
  intro x hx
  have hcx : ContinuousAt g x := hc.continuousOn.continuousAt (isOpen_interior.mem_nhds hx)
  exact (intervalIntegral.integral_hasDerivAt_right hg.intervalIntegrable
    hm.ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter hcx).const_sub _

private lemma revenue_enn (hD : MagnitudeScope D f) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (revenueCurve D p) = ENNReal.ofReal p * D (Set.Ici p) := by
  have := hD.2.1.1
  rw [revenueCurve, survival, ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal (measure_ne_top D _)]

private lemma optimum (hD : MagnitudeScope D f) :
    ∃ q : ℝ, 0 ≤ q ∧ scalarRevenue D = ENNReal.ofReal (revenueCurve D q) ∧
      ∀ p : ℝ, 0 ≤ p → revenueCurve D p ≤ revenueCurve D q := by
  obtain ⟨q, hq, he⟩ := hD.2.2
  rw [← revenue_enn hD hq] at he
  refine ⟨q, hq, he, fun p hp => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ revenueCurve D q from mul_nonneg hq ENNReal.toReal_nonneg)).mp
  rw [← he, revenue_enn hD hp]
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

private lemma adjusted_slope (hD : MagnitudeScope D f) {a b : ℝ}
    (ha : a ∈ lawSupport D) (hb : b ∈ lawSupport D) (hab : a < b) (c : ℝ) :
    ∃ z ∈ interior (lawSupport D), a < z ∧ z < b ∧
    (b + c) * survival D b - (a + c) * survival D a =
      (b - a) * (f z).toReal * (-virtualValue D f z - c) := by
  obtain ⟨hc, hd⟩ := survival_calculus hD
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope
    (fun x => (x + c) * survival D x) (fun x => 1 * survival D x + (x+c) * (-(f x).toReal))
    hab ((continuous_id.add continuous_const).mul hc).continuousOn
    (fun x hx => ((hasDerivAt_id' x).add_const c).mul (hd x (inside_between hD ha hb hx)))
  have hi := inside_between hD ha hb hz
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 z hi
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨z, hi, hz.1, hz.2, ?_⟩
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he, virtualValue]
  field_simp
  ring

private lemma support_line (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t p : ℝ} (ht : t ∈ interior (lawSupport D)) (hp : p ∈ lawSupport D) :
    (p + reverseVirtual D f t) * survival D p ≤ (t + reverseVirtual D f t) * survival D t := by
  rcases lt_trichotomy p t with h | rfl | h
  · obtain ⟨z, hz, _, hzt, he⟩ := adjusted_slope hD hp (interior_subset ht) h (reverseVirtual D f t)
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonneg.mpr (neg_le_neg (hreg hz ht hzt.le)))
  · exact le_rfl
  · obtain ⟨z, hz, htz, _, he⟩ := adjusted_slope hD (interior_subset ht) hp h (reverseVirtual D f t)
    apply sub_nonpos.mp
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonpos.mpr (neg_le_neg (hreg ht hz htz.le)))

private lemma half_survival (hD : RegularMagnitude D) {t : ℝ}
    (ht : 0 ≤ t) (htr : t ≤ (scalarRevenue D).toReal) : 1 / 2 ≤ survival D t := by
  obtain ⟨f, hD, hreg⟩ := hD
  obtain ⟨q, hq, he, _⟩ := optimum hD
  rw [he, ENNReal.toReal_ofReal (show 0 ≤ revenueCurve D q from mul_nonneg hq ENNReal.toReal_nonneg)] at htr
  obtain ⟨l, hl, hl0, _, hls⟩ := support_left hD
  rcases le_or_gt t l with h | h
  · linarith [tail_anti hD h]
  have ht0 := hl0.trans_lt h
  have hs : survival D q ≤ 1 := by have := hD.2.1.1; exact measureReal_le_one
  have htq : t ≤ q := htr.trans (mul_le_of_le_one_right hq hs)
  have hsq : 0 < survival D q := pos_of_mul_pos_right (ht0.trans_le htr) hq
  have hti := inside_tail hD hl h (hsq.trans_le (tail_anti hD htq))
  have hqi := inside_tail hD hl (h.trans_le htq) hsq
  have h1 := support_line hD hreg hti hl
  rw [hls, mul_one] at h1
  have h2 := support_line hD hreg hti (interior_subset hqi)
  unfold revenueCurve at htr
  by_contra! hlt
  rcases le_total 0 (reverseVirtual D f t) with hc | hc
  · have hct : reverseVirtual D f t < t := by
      nlinarith [mul_lt_mul_of_pos_left hlt (add_pos_of_pos_of_nonneg ht0 hc)]
    nlinarith [mul_nonneg hc hsq.le, mul_lt_mul_of_pos_left hlt (add_pos_of_pos_of_nonneg ht0 hc)]
  · nlinarith [mul_le_mul_of_nonpos_left (tail_anti hD htq) hc,
      mul_lt_mul_of_pos_left hlt ht0]

private lemma revenue_finite (hD : RegularMagnitude D) : scalarRevenue D ≠ ∞ := by
  obtain ⟨_, h, _⟩ := hD
  obtain ⟨_, _, hq, _⟩ := optimum h
  rw [hq]
  exact ENNReal.ofReal_ne_top

private lemma regular_half {E : Measure ℝ} (h : RegularMagnitude E) : FiniteMonopolyPrice E ∧ HalfTail E := by
  have he := half_survival h (t := (scalarRevenue E).toReal) ENNReal.toReal_nonneg le_rfl
  have hfin := revenue_finite h
  obtain ⟨f,hD,_⟩ := h
  have := hD.2.1.1
  refine ⟨hD.2.2, le_trans (b := E (Set.Ici (scalarRevenue E).toReal)) ?_ ?_⟩
  · apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
    norm_num [ENNReal.toReal_div]
    exact he
  apply measure_mono
  intro x hx
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (ENNReal.toReal_nonneg.trans hx)).mpr hx

variable {ι : Type} [Fintype ι]

private def payoff (b : Bool) (v : Values ι) (e : Values ι × ℝ) : ℝ :=
  (if b then binaryValue v e.1 else dot v e.1) - e.2

private def prefers (b : Bool) (v : Values ι) (e d : Values ι × ℝ) : Prop :=
  payoff b v e ≤ payoff b v d ∧ (payoff b v e = payoff b v d → e.2 ≤ d.2)

private lemma prefers_trans {b : Bool} {v : Values ι} {e d w : Values ι × ℝ}
    (h : prefers b v e d) (k : prefers b v d w) : prefers b v e w := by
  refine ⟨h.1.trans k.1, fun he => ?_⟩
  exact (h.2 (by linarith [h.1, k.1])).trans (k.2 (by linarith [h.1, k.1]))

private lemma measurable_payoff (b : Bool) (f : Values ι → Values ι × ℝ) (hf : Measurable f) :
    Measurable (fun v => payoff b v (f v)) := by
  cases b <;> simp only [payoff, Bool.false_eq_true, ↓reduceIte, binaryValue, dot] <;> fun_prop

private lemma select_best (b : Bool) (M : Menu ι) (hm : M.Nonempty) :
    ∃ d : Values ι → Values ι × ℝ, Measurable d ∧
      ∀ v, d v ∈ M ∧ ∀ e ∈ M, prefers b v e (d v) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at hm
  | @insert x M hx ih =>
    by_cases hn : M.Nonempty
    · obtain ⟨d, hd, hmax⟩ := ih hn
      let c (v : Values ι) := if prefers b v (d v) x then x else d v
      have hc : Measurable c := by
        have ha := measurable_payoff b d hd
        have hb := measurable_payoff b (fun _ => x) measurable_const
        exact Measurable.ite ((measurableSet_le ha hb).inter
          ((measurableSet_eq_fun ha hb).imp (measurableSet_le hd.snd measurable_const)))
          measurable_const hd
      refine ⟨c, hc, fun v => ?_⟩
      have hxx (e : Values ι × ℝ) : prefers b v e e := ⟨le_rfl, fun _ => le_rfl⟩
      unfold c
      split_ifs with h
      · refine ⟨Finset.mem_insert_self _ _, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · exact hxx _
        exact prefers_trans ((hmax v).2 e h') h
      · refine ⟨Finset.mem_insert_of_mem (hmax v).1, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · constructor
          · exact le_of_not_gt fun hlt => h ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
          · exact fun heq => le_of_not_gt fun hlt => h ⟨heq.ge, fun _ => hlt.le⟩
        exact (hmax v).2 e h'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => x, measurable_const, fun v => ⟨Finset.mem_singleton_self _,
        fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl, fun _ => le_rfl⟩⟩⟩

private lemma best_spec {M : Menu ι} {v : Values ι} {b : Bool} {d : Values ι × ℝ}
    (hd : d ∈ M) (h : ∀ e ∈ M, prefers b v e d) :
    menuValue b M v = payoff b v d ∧ menuPayment b M v = d.2 := by
  have hv : menuValue b M v = payoff b v d := by
    refine IsGreatest.csSup_eq ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (h e he).1
  refine ⟨hv, IsGreatest.csSup_eq ⟨⟨d, hd, rfl, hv.symm⟩, ?_⟩⟩
  rintro _ ⟨e, he, rfl, heq⟩
  exact (h e he).2 (heq.trans hv)

private lemma winner (b : Bool) {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    ∃ e ∈ M, payoff b v e = menuValue b M v ∧ e.2 = menuPayment b M v ∧
      ∀ d ∈ M, prefers b v d e := by
  obtain ⟨d, _, h⟩ := select_best b M hm
  obtain ⟨he, hb⟩ := h v
  obtain ⟨hv, hp⟩ := best_spec he hb
  exact ⟨d v, he, hv.symm, hp.symm, hb⟩

private lemma valid_activation {p : Values ι} (hp : ∀ i, 0 ≤ p i) : ValidMenu (activation p) := by
  classical
  refine ⟨by simp [HasFree, activation], ?_⟩
  intro e he
  rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨T,_,rfl⟩ | rfl | rfl
  · exact ⟨Finset.sum_nonneg fun i _ => hp i, fun i => by by_cases hi : i ∈ T <;> simp [hi]⟩
  · simp
  · simp

private lemma deact_free (p : Values ι) : HasFree (deactivation p) := by
  classical
  simp [HasFree, deactivation]

private lemma rev_entry (p : Values ι) (e : Values ι × ℝ) :
    e ∈ activation p ↔ (1 - e.1, e.2) ∈ deactivation p := by
  classical
  have rev (T : Finset ι) : 1 - (fun i => if i ∈ T then (1:ℝ) else 0) =
      (fun i => if i ∈ (Finset.univ \ T) then (1:ℝ) else 0) := by
    funext i
    by_cases h : i ∈ T <;> simp [h]
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  constructor
  · intro he
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩)
      simp only [rev, ← Finset.compl_eq_univ_sdiff, compl_compl]
    · simpa using (deact_free p).2
    · simpa using (deact_free p).1
  · have back (z : Values ι × ℝ) (hz : z ∈ deactivation p) : (1-z.1,z.2) ∈ activation p := by
      rw [deactivation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨T,_,rfl⟩ | rfl | rfl
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
          (Finset.subset_univ _), ?_⟩)
        simp only [rev]
      · simpa using hf.2
      · simpa using hf.1
    intro he
    simpa using back _ he

private lemma deact_payment (p v : Values ι) :
    menuPayment false (activation p) (-v) = menuPayment false (deactivation p) v := by
  classical
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  obtain ⟨x,hx,_,px,hmax⟩ := winner false ⟨_, hf.1⟩ (-v)
  have hx' := (rev_entry p x).mp hx
  have hh (e : Values ι × ℝ) (he : e ∈ deactivation p) : prefers false v e (1-x.1,x.2) := by
    have he' : (1-e.1,e.2) ∈ activation p := (rev_entry p _).mpr (by simpa using he)
    have hy := hmax _ he'
    have h1 := dot_rev v (1-e.1)
    rw [sub_sub_cancel] at h1
    simp only [prefers, payoff, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    rw [dot_rev v x.1]
    exact ⟨by linarith [hy.1], fun eh => hy.2 (by linarith)⟩
  exact px.symm.trans (best_spec hx' hh).2.symm

variable [DecidableEq ι]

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

private lemma cube_mono (a b : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (F : Finset ι → ℝ) (hm : Monotone F) : cubeExpectation a F ≤ cubeExpectation b F := by
  let p (U : Finset ι) (i : ι) := if i ∈ U then b i else a i
  have h (U : Finset ι) : cubeExpectation a F ≤ cubeExpectation (p U) F := by
    induction U using Finset.induction_on with
    | empty => simp [p]
    | @insert i U hi ih =>
      refine ih.trans ?_
      rw [split_cube _ _ i, split_cube (p (insert i U)) _ i]
      refine Finset.sum_le_sum fun S _ => ?_
      have he : (∏ j ∈ Finset.univ.erase i, if j ∈ S then p (insert i U) j else 1-p (insert i U) j) =
          ∏ j ∈ Finset.univ.erase i, if j ∈ S then p U j else 1-p U j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [p, (Finset.mem_erase.mp hj).1]
      rw [he]
      apply mul_le_mul_of_nonneg_left
      · simp only [p, Finset.mem_insert_self, ↓reduceIte, if_neg hi]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hab i))
          (sub_nonneg.mpr (hm (Finset.subset_insert i S)))]
      · refine Finset.prod_nonneg fun j _ => ?_
        have hp : p U j ∈ Set.Icc (0 : ℝ) 1 := by unfold p; split; exact hb j; exact ha j
        split
        · exact hp.1
        · exact sub_nonneg.mpr hp.2
  simpa [p] using h Finset.univ

private lemma fair_shield (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, 1 / 2 ≤ a i) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    1 / 2 ≤ cubeExpectation a (fun S => if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0) := by
  let b (_ : ι) : ℝ := 1 / 2
  let F (S : Finset ι) : ℝ := if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0
  have hm : Monotone F := by
    intro S T hst
    unfold F
    have hsum : (∑ i ∈ S, r i) ≤ ∑ i ∈ T, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => hr i
    split_ifs with h h' <;> norm_num
    exact h' (h.trans hsum)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by norm_num [b]
  refine le_trans ?_ (cube_mono b a hb ha hf F hm)
  have hc : cubeExpectation b (fun S => F Sᶜ) = cubeExpectation b F := by
    simpa only [b, show (1:ℝ)-1/2 = 1/2 by norm_num] using complement_cube b F
  have hpair (S : Finset ι) : 1 ≤ F S + F Sᶜ := by
    have h : (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i ∨ (∑ i, r i) / 2 ≤ ∑ i ∈ Sᶜ, r i := by
      rcases le_total (∑ i ∈ S, r i) (∑ i ∈ Sᶜ, r i) with h | h
      · right
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add h le_rfl)
      · left
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add le_rfl h)
    unfold F
    rcases h with h | h <;> rw [if_pos h] <;> split <;> norm_num
  have hp : cubeExpectation b (fun _ => 1) ≤ cubeExpectation b F + cubeExpectation b (fun S => F Sᶜ) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpair S) (wt_nonneg hb S)
  rw [hc, cube_one] at hp
  linarith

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

private def earned (S : Finset ι) (r : ι → ℝ) (U : Finset ι) : ℝ :=
  (∑ i ∈ U, if i ∈ S then r i / 2 else 0) *
    (if (∑ i, if i ∈ S then 0 else r i) / 2 ≤ ∑ i ∈ U, if i ∈ S then 0 else r i then 1 else 0)

private lemma half_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ x/2 := by linarith

private lemma earned_nonneg (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (U : Finset ι) :
    0 ≤ earned S r U := by
  apply mul_nonneg (Finset.sum_nonneg fun i _ => by split; exact half_nonneg (hr _); exact le_rfl)
  split <;> norm_num

private lemma earned_mean (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (a : ι → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hf : ∀ i, 1/2 ≤ a i) :
    (∑ i ∈ S, r i) ≤ 8 * cubeExpectation a (earned S r) := by
  let b (i : ι) := if i ∈ S then 0 else r i
  let w (i : ι) := if i ∈ S then r i / 2 else 0
  let G (U : Finset ι) : ℝ := if (∑ i, b i) / 2 ≤ ∑ i ∈ U, b i then 1 else 0
  have hb (i : ι) : 0 ≤ b i := by unfold b; split; exact le_rfl; exact hr i
  have heg : 1/2 ≤ cubeExpectation a G := fair_shield a ha hf b hb
  have err (U : Finset ι) : (∑ i ∈ U, w i * (1 - a i) * (G U - G (U.erase i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases h : i ∈ S
    · have he : ∑ j ∈ U.erase i, b j = ∑ j ∈ U, b j := by
        simpa [show b i = 0 by simp [b,h]] using Finset.sum_erase_add U b hi
      simp [G, he]
    · simp [w,h]
  have hw : (∑ i ∈ S, r i) / 4 ≤ ∑ i, w i * a i := by
    have h1 : (∑ i ∈ S, r i) / 4 = ∑ i, w i * (1/2) := by
      rw [← Finset.sum_mul, show (∑ i, w i) = (∑ i ∈ S, r i) / 2 by
        simp [w, Finset.sum_ite_mem, Finset.sum_div]]
      ring
    rw [h1]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i)
      (by unfold w; split; exact half_nonneg (hr _); exact le_rfl)
  have eq : cubeExpectation a (earned S r) = (∑ i, w i * a i) * cubeExpectation a G := by
    change cubeExpectation a (fun U => countPositive w U * G U) = _
    rw [covariance]
    simp only [err]
    simp [cubeExpectation]
  have hn : 0 ≤ ∑ i ∈ S, r i := Finset.sum_nonneg fun i _ => hr i
  rw [eq]
  linarith [mul_le_mul hw heg (by norm_num) (by linarith)]

private lemma sum_off (S : Finset ι) (r : ι → ℝ) :
    (∑ i, if i ∈ S then 0 else r i) = ∑ i ∈ Finset.univ \ S, r i := by
  have h : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [← h, Finset.sum_filter]; simp

private lemma collect_payment (S U : Finset ι) (r p v : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i) (hpS : ∀ i ∈ S, p i = r i / 2)
    (hs : (∑ i ∈ S, r i) ≤ ∑ i ∈ Finset.univ \ S, r i)
    (hv : ∀ i ∉ S, v i ≤ 0)
    (hu : ∀ i ∈ U, if i ∈ S then r i ≤ v i else r i ≤ -v i) :
    earned S r U ≤ menuPayment false (activation p) v := by
  classical
  obtain ⟨e,he,ue,pe,be⟩ := winner false ⟨_, (valid_activation hp).1.1⟩ v
  have hn := (valid_activation hp).2 _ he |>.1
  unfold earned
  split_ifs with hw
  case neg => rw [mul_zero, ← pe]; exact hn
  rw [mul_one]
  let T := Finset.univ.filter fun i => p i ≤ v i
  let a : Values ι := fun i => if i ∈ T then 1 else 0
  let q := ∑ i ∈ T, p i
  have hentry : (a,q) ∈ activation p := Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨T, Finset.mem_powerset.mpr (Finset.subset_univ _), by
      apply Prod.ext
      · funext i; by_cases hi : i ∈ T <;> simp [a,hi]
      · rfl⟩)
  have util (R : Finset ι) : payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) =
      ∑ i, if i ∈ R then v i - p i else 0 := by
    simp [payoff, dot, mul_ite, Finset.sum_ite_mem, Finset.sum_sub_distrib]
  have ha : payoff false v (a,q) = ∑ i, max (v i-p i) 0 := by
    rw [show payoff false v (a,q) = _ from util T]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i ≤ v i
    · simp [T,h,max_eq_left (sub_nonneg.mpr h)]
    · simp [T,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have h0 : 0 ≤ payoff false v (a,q) := by
    rw [ha]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h1 : (∑ i, v i) ≤ payoff false v (a,q) := by
    rw [ha]
    have hsum : (∑ i, v i) ≤ (∑ i, max (v i-p i) 0) +
        (∑ i ∈ S, r i) / 2 - (∑ i ∈ U, if i ∈ S then 0 else r i) := by
      rw [Finset.sum_div, ← show (∑ i, if i ∈ S then r i/2 else 0) = ∑ i ∈ S, r i/2 by
        rw [Finset.sum_ite_mem, Finset.univ_inter],
        ← show (∑ i, if i ∈ U then (if i ∈ S then 0 else r i) else 0) =
          ∑ i ∈ U, if i ∈ S then 0 else r i by rw [Finset.sum_ite_mem, Finset.univ_inter],
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [if_pos hi, ite_self, sub_zero]
        linarith [le_max_left (v i - p i) (0:ℝ), hpS i hi]
      by_cases hj : i ∈ U
      · have h := hu i hj
        rw [if_neg hi] at h
        rw [if_neg hi, if_pos hj, if_neg hi]
        linarith [le_max_right (v i - p i) (0:ℝ)]
      rw [if_neg hi, if_neg hj]
      linarith [hv i hi, le_max_right (v i - p i) (0:ℝ)]
    rw [sum_off] at hw
    linarith
  have hbest : payoff false v e ≤ payoff false v (a,q) := by
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨R,_,rfl⟩ | rfl | rfl
    · rw [ha]
      convert (show payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) ≤
          ∑ i, max (v i-p i) 0 from ?_) using 1
      · congr 2; funext i; by_cases hi : i ∈ R <;> simp [hi]
      rw [util R]
      exact Finset.sum_le_sum fun i _ => by split; exact le_max_left _ _; exact le_max_right _ _
    · simpa [payoff,dot] using h0
    · simpa [payoff,dot] using h1
  rw [← pe]
  refine le_trans ?_ ((be _ hentry).2 (le_antisymm (be _ hentry).1 hbest))
  change _ ≤ ∑ i ∈ T, p i
  rw [Finset.sum_ite_mem]
  have hsub : U ∩ S ⊆ T := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
    have h := hu i h1
    rw [if_pos h2] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hpS i h2, hr i]⟩
  exact le_trans (Finset.sum_le_sum (fun i hi => (hpS i (Finset.mem_inter.mp hi).2).ge))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hp i)

private lemma rectangle_bound (F : Marginals ι) (hF : ProbabilityMarginals F)
    (L H : ι → Set ℝ) (hL : ∀ i, MeasurableSet (L i)) (hH : ∀ i, MeasurableSet (H i))
    (hpos : ∀ i, F i (L i) ≠ 0)
    (hh : ∀ i, 1 / 2 ≤ (F i).real (L i ∩ H i) / (F i).real (L i))
    (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (G : Values ι → ℝ≥0∞)
    (hG : ∀ (v : Values ι) (U : Finset ι), (∀ i, v i ∈ L i) → (∀ i ∈ U, v i ∈ H i) →
      ENNReal.ofReal (earned S r U) ≤ G v) :
    (∏ i, F i (L i)) * ENNReal.ofReal (∑ i ∈ S, r i) ≤ 8 * ∫⁻ v in Set.univ.pi L, G v ∂Measure.pi F := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let a (i : ι) := (F i).real (L i ∩ H i) / (F i).real (L i)
  have hl (i : ι) : 0 < (F i).real (L i) := ENNReal.toReal_pos (hpos i) (measure_ne_top _ _)
  have ha (i : ι) : a i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_trans (by norm_num) (hh i), (div_le_one (hl i)).mpr (measureReal_mono Set.inter_subset_left)⟩
  let C (U : Finset ι) (i : ι) := if i ∈ U then L i ∩ H i else L i \ H i
  let B (U : Finset ι) := Set.univ.pi (C U)
  have hm (U : Finset ι) : MeasurableSet (B U) := by
    refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
    unfold C; split; exact (hL i).inter (hH i); exact (hL i).diff (hH i)
  have hb {U : Finset ι} {v : Values ι} (h : v ∈ B U) (i : ι) :
      v i ∈ L i ∧ (i ∈ U ↔ v i ∈ H i) := by
    have hv := h i (Set.mem_univ i)
    by_cases hi : i ∈ U <;> simp [C,hi] at hv ⊢ <;> exact hv
  have hd : (↑(Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint B := by
    intro U _ V _ hne
    exact Set.disjoint_left.mpr fun v hu hv => hne (Finset.ext fun i =>
      (hb hu i).2.trans (hb hv i).2.symm)
  have hsub : (⋃ U ∈ (Finset.univ : Finset (Finset ι)), B U) ⊆ Set.univ.pi L := by
    intro v hv i _
    obtain ⟨U,_,h⟩ := Set.mem_iUnion₂.mp hv
    exact (hb h i).1
  have hprob (U : Finset ι) : Measure.pi F (B U) = (∏ i, F i (L i)) * ENNReal.ofReal (wt a U) := by
    have he : (Measure.pi F).real (B U) = (∏ i, (F i).real (L i)) * wt a U := by
      unfold B
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, wt, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hposi := hl i
      by_cases h : i ∈ U
      · simp only [C,if_pos h, ← measureReal_def, a]
        field_simp
      · simp only [C,if_neg h, ← measureReal_def,a,mul_sub,mul_one]
        have eq : (F i).real (L i) * ((F i).real (L i ∩ H i) / (F i).real (L i)) =
            (F i).real (L i ∩ H i) := by field_simp
        rw [eq]
        linarith [measureReal_inter_add_diff (μ := F i) (s := L i) (hH i)]
    have hp : (∏ i, (F i).real (L i)) = (∏ i, F i (L i)).toReal :=
      (ENNReal.toReal_prod _ _).symm
    rw [hp] at he
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi F) (B U)), ← measureReal_def, he,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by rw [← Measure.pi_pi]; exact measure_ne_top _ _)]
  have he := earned_mean S r hr a ha hh
  let A := ∏ i, F i (L i)
  calc
    _ ≤ A * ENNReal.ofReal (8 * cubeExpectation a (earned S r)) := by
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _
    _ = 8 * ∑ U, ENNReal.ofReal (earned S r U) * Measure.pi F (B U) := by
      rw [cube_eq, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
        ENNReal.ofReal_sum_of_nonneg (fun U _ => mul_nonneg (wt_nonneg ha U) (earned_nonneg S r hr U))]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [hprob, ENNReal.ofReal_mul (wt_nonneg ha U)]
      unfold A
      ac_rfl
    _ ≤ 8 * ∫⁻ v in ⋃ U ∈ (Finset.univ : Finset (Finset ι)), B U, G v ∂Measure.pi F := by
      rw [lintegral_biUnion_finset hd (fun U _ => hm U) G]
      apply mul_le_mul_right
      refine Finset.sum_le_sum fun U _ => ?_
      rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hm U)] with v hv
      exact hG v U (fun i => (hb hv i).1) fun i hi => (hb hv i).2.mp hi
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hsub) _

private lemma tail_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L H : Set ℝ}
    (hl : D L ≠ 0) (hh : MeasurableSet H)
    (h : (1/2 : ℝ≥0∞) ≤ conditionalLaw D L H) : 1/2 ≤ D.real (L ∩ H) / D.real L := by
  rw [conditionalLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hh, Set.inter_comm] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hl) (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div] at ht
  norm_num at ht
  rw [measureReal_def, measureReal_def]
  simpa [div_eq_mul_inv, mul_comm] using ht

private lemma branch_finite {D : Measure ℝ} [IsProbabilityMeasure D] (h : FiniteMonopolyPrice D) :
    scalarRevenue D ≠ ∞ := by
  obtain ⟨p,_,he⟩ := h
  rw [he]; finiteness

private def posPrice (F : Marginals ι) (i : ι) := (branchRevenue (F i) true).toReal / 2
private def negPrice (F : Marginals ι) (i : ι) := (branchRevenue (F i) false).toReal / 2
private def earnPos (F : Marginals ι) (v : Values ι) :=
  ENNReal.ofReal (menuPayment false (activation (posPrice F)) v)
private def earnNeg (F : Marginals ι) (v : Values ι) :=
  ENNReal.ofReal (menuPayment false (deactivation (negPrice F)) v)

private lemma side_pay (F : Marginals ι) (hf : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0)
    (hp : ∀ i ∈ S, FiniteMonopolyPrice (positiveBranch (F i)) ∧ HalfTail (positiveBranch (F i)))
    (hn : ∀ i ∉ S, FiniteMonopolyPrice (negativeBranch (F i)) ∧ HalfTail (negativeBranch (F i))) :
    signWeight F S * phi F S ≤ 8 * ∫⁻ v in Set.univ.pi (sideSet S), earnPos F v ∂Measure.pi F ∨
    signWeight F S * phi F S ≤ 8 * ∫⁻ v in Set.univ.pi (sideSet S), earnNeg F v ∂Measure.pi F := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  have hL (i : ι) : F i (sideSet S i) ≠ 0 := by
    rw [sign_eq] at hs
    exact Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)
  let R (i : ι) := if i ∈ S then branchRevenue (F i) true else branchRevenue (F i) false
  let r (i : ι) := (R i).toReal
  have hr (i : ι) : 0 ≤ r i := ENNReal.toReal_nonneg
  let mag (i : ι) (x : ℝ) := if i ∈ S then x else -x
  let H (i : ι) := {x | R i ≤ ENNReal.ofReal (mag i x)}
  have hm (i : ι) : MeasurableSet (H i) := by
    have hmag : Measurable (mag i) := by unfold mag; split_ifs <;> fun_prop
    exact measurableSet_le measurable_const hmag.ennreal_ofReal
  have ht (i : ι) : R i ≠ ∞ ∧ 1 / 2 ≤ (F i).real (sideSet S i ∩ H i) / (F i).real (sideSet S i) := by
    constructor
    · by_cases hi : i ∈ S
      · have : IsProbabilityMeasure (positiveBranch (F i)) := probability_cond
          (by simpa [sideSet,hi] using hL i)
        simpa [R,hi,branchRevenue] using branch_finite (hp i hi).1
      · have : IsProbabilityMeasure (conditionalLaw (F i) (Set.Iio 0)) := probability_cond
          (by simpa [sideSet,hi] using hL i)
        have : IsProbabilityMeasure (negativeBranch (F i)) := Measure.isProbabilityMeasure_map (by fun_prop)
        simpa [R,hi,branchRevenue] using branch_finite (hn i hi).1
    · apply tail_cond (hL i) (hm i)
      by_cases hi : i ∈ S
      · simpa [sideSet, H, R, mag, hi, branchRevenue, HalfTail, positiveBranch] using (hp i hi).2
      · have hb := (hn i hi).2
        unfold HalfTail at hb
        have hmeas : MeasurableSet {x | scalarRevenue (negativeBranch (F i)) ≤ ENNReal.ofReal x} :=
          measurableSet_le measurable_const measurable_id.ennreal_ofReal
        rw [show negativeBranch (F i) = Measure.map (fun x : ℝ => -x) (conditionalLaw (F i) (Set.Iio 0)) from rfl,
          Measure.map_apply (f := fun x : ℝ => -x) (by fun_prop)
            (show MeasurableSet {x | scalarRevenue (Measure.map (fun y : ℝ => -y) (conditionalLaw (F i) (Set.Iio 0))) ≤ ENNReal.ofReal x} from hmeas)] at hb
        simpa [sideSet,H,R,mag,hi,branchRevenue,negativeBranch,Set.preimage] using hb
  have hu (v : Values ι) (U : Finset ι) (hv : ∀ i, v i ∈ sideSet S i) (hu : ∀ i ∈ U, v i ∈ H i)
      (i : ι) (hi : i ∈ U) : r i ≤ mag i (v i) := by
    have hnn : 0 ≤ mag i (v i) := by
      unfold mag; split_ifs with h
      · exact ((sign_mem hv i).1 h).le
      · exact neg_nonneg.mpr ((sign_mem hv i).2 h).le
    exact ENNReal.toReal_le_of_le_ofReal hnn (hu i hi)
  have ha : aBar F S = ENNReal.ofReal (∑ i ∈ S, r i) := by
    rw [aBar, ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i)]
    exact Finset.sum_congr rfl fun i hi => by unfold r; rw [ENNReal.ofReal_toReal (ht i).1]; simp [R,hi]
  have hb : bBar F S = ENNReal.ofReal (∑ i ∈ Sᶜ, r i) := by
    rw [bBar, Finset.compl_eq_univ_sdiff, ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i)]
    exact Finset.sum_congr rfl fun i hi => by unfold r; rw [ENNReal.ofReal_toReal (ht i).1]; simp [R,(Finset.mem_sdiff.mp hi).2]
  rcases le_total (∑ i ∈ S,r i) (∑ i ∈ Sᶜ,r i) with h | h
  · left
    rw [phi, ha, hb, min_eq_left (ENNReal.ofReal_le_ofReal h), sign_eq]
    refine rectangle_bound F hf _ H (sideMeas _) hm hL (fun i => (ht i).2) _ r hr _ ?_
    intro v U hv hU
    refine ENNReal.ofReal_le_ofReal (collect_payment S U r (posPrice F) v hr
      (fun _ => half_nonneg ENNReal.toReal_nonneg) (fun i hi => by simp [posPrice,r,R,hi])
      (by simpa [Finset.compl_eq_univ_sdiff] using h) (fun i hi => ((sign_mem hv i).2 hi).le) ?_)
    intro i hi
    by_cases he : i ∈ S <;> simpa [he,mag] using hu v U hv hU i hi
  · right
    rw [phi, ha, hb, min_eq_right (ENNReal.ofReal_le_ofReal h), sign_eq]
    refine rectangle_bound F hf _ H (sideMeas _) hm hL (fun i => (ht i).2) _ r hr _ ?_
    intro v U hv hU
    rw [earnNeg, ← deact_payment]
    refine ENNReal.ofReal_le_ofReal (collect_payment Sᶜ U r (negPrice F) (-v) hr
      (fun _ => half_nonneg ENNReal.toReal_nonneg)
      (fun i hi => by simp [negPrice,r,R,Finset.mem_compl.mp hi])
      (by rw [← Finset.compl_eq_univ_sdiff, compl_compl]; exact h) ?_ ?_)
    · intro i hi
      exact neg_nonpos.mpr ((sign_mem hv i).1 (by simpa using hi)).le
    · intro i hi
      by_cases he : i ∈ S <;> simpa [he,mag] using hu v U hv hU i hi

private lemma earnPos_le (F : Marginals ι) :
    (∫⁻ v, earnPos F v ∂Measure.pi F) ≤ sRevBoth (productLaw F) :=
  le_max_of_le_left (le_iSup_of_le (posPrice F)
    (le_iSup_of_le (fun _ => half_nonneg ENNReal.toReal_nonneg) le_rfl))

private lemma earnNeg_le (F : Marginals ι) :
    (∫⁻ v, earnNeg F v ∂Measure.pi F) ≤ sRevBoth (productLaw F) :=
  le_max_of_le_right (le_iSup_of_le (negPrice F)
    (le_iSup_of_le (fun _ => half_nonneg ENNReal.toReal_nonneg) le_rfl))

private lemma side_bound {Q : ℕ} (F : Marginals (Fin Q)) (S : Finset (Fin Q))
    (hF : RegularOrthant F S) :
    min (aBar F S) (bBar F S) ≤ 8 * sRevBoth (productLaw F) := by
  have h : signWeight F S = 1 := by
    apply Finset.prod_eq_one
    intro i _
    split_ifs with hi
    · exact hF.1.2.2.2.1 i hi
    · exact hF.1.2.2.2.2 i hi
  have hs := side_pay F hF.1.1 S (by rw [h]; exact one_ne_zero)
    (fun i hi => regular_half (hF.2.1 i hi)) (fun i hi => regular_half (hF.2.2 i hi))
  rw [h, one_mul] at hs
  have hl (g : Values (Fin Q) → ℝ≥0∞) :
      (∫⁻ v in Set.univ.pi (sideSet S), g v ∂Measure.pi F) ≤ ∫⁻ v, g v ∂Measure.pi F :=
    (lintegral_mono_set (Set.subset_univ _)).trans (by rw [Measure.restrict_univ])
  exact hs.elim (fun hp => hp.trans (mul_le_mul_right ((hl _).trans (earnPos_le F)) _))
    (fun hn => hn.trans (mul_le_mul_right ((hl _).trans (earnNeg_le F)) _))


end

private lemma layer_bound (D : Measure ℝ) [IsProbabilityMeasure D] (hD : D (Set.Iio 0) = 0)
    {t n : ℝ} (ht : 0 < t) (hn : 1 ≤ n) : coreMean D t ≤
    ENNReal.ofReal (t/n) + scalarRevenue D * ENNReal.ofReal (Real.log n) := by
  let a := t/n
  have hn0 : 0 < n := by linarith
  have ha : 0 < a := div_pos ht hn0
  have hat : a ≤ t := div_le_self ht.le hn
  let u (x : ℝ) := if x ≤ t then x else 0
  have hu : 0 ≤ᵐ[D] u := by
    have h : ∀ᵐ x ∂D, 0 ≤ x := by simpa [ae_iff,Set.Iio] using hD
    filter_upwards [h] with x hx
    change 0 ≤ u x
    unfold u; split; exact hx; exact le_rfl
  have hmm : Measurable u := Measurable.ite measurableSet_Iic measurable_id measurable_const
  let P (x : ℝ) := D {y | x ≤ u y}
  have he : coreMean D t = ∫⁻ x in Set.Ioi 0, P x := lintegral_eq_lintegral_meas_le D hu hmm.aemeasurable
  have hde {x y : ℝ} (h : x ≤ y) : Disjoint (Set.Ioc x y) (Set.Ioi y) :=
    Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  have hzero : (∫⁻ x in Set.Ioi t, P x) = 0 := by
    have hz (x : ℝ) (hx : t < x) : P x = 0 := by
      have h : {y | x ≤ u y} = ∅ := by
        ext y; simp only [Set.mem_setOf_eq,Set.notMem_empty,iff_false]
        unfold u; split_ifs <;> linarith
      rw [show P x = D {y | x ≤ u y} from rfl,h,measure_empty]
    have h : (∫⁻ x in Set.Ioi t, P x) = ∫⁻ _x in Set.Ioi t, (0 : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx => hz x hx
    simpa using h
  rw [he,← Set.Ioc_union_Ioi_eq_Ioi ha.le,lintegral_union measurableSet_Ioi (hde ha.le),
    ← Set.Ioc_union_Ioi_eq_Ioi hat,lintegral_union measurableSet_Ioi (hde hat),hzero,add_zero]
  apply add_le_add
  · apply le_trans (b := ∫⁻ _x in Set.Ioc 0 a, (1:ℝ≥0∞)) (lintegral_mono fun x => prob_le_one)
    rw [setLIntegral_const,Real.volume_Ioc,sub_zero,one_mul]
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hat]
    exact continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
  have heq : (∫⁻ x in Set.Ioc a t, ENNReal.ofReal (x⁻¹)) = ENNReal.ofReal (Real.log n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact inv_nonneg.mpr (ha.trans hx.1).le), ← intervalIntegral.integral_of_le hat,
      integral_inv_of_pos ha ht, show t/a = n by unfold a; field_simp]
  rw [← heq, ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 := ha.trans hx.1
  have hsub : {y | x ≤ u y} ⊆ Set.Ici x := by
    intro y hy
    change x ≤ u y at hy
    unfold u at hy
    split_ifs at hy
    · exact hy
    linarith
  have hrev : ENNReal.ofReal x * D (Set.Ici x) ≤ scalarRevenue D :=
    le_iSup_of_le x (le_iSup_of_le hx0.le le_rfl)
  apply le_trans (measure_mono hsub)
  apply le_trans _ (mul_le_mul_left hrev _)
  rw [mul_right_comm,← ENNReal.ofReal_mul hx0.le,mul_inv_cancel₀ hx0.ne',ENNReal.ofReal_one,one_mul]

private lemma block_bound {J : Type} [Fintype J] [DecidableEq J] (W : Marginals J)
    (hw : nonnegativeLaws W) (hreg : ∀ j, RegularMagnitude (W j)) [Nonempty J]
    {n : ℝ} (hn : 1 ≤ n) (hcard : (Fintype.card J:ℝ) ≤ n) :
    optClassical (productLaw W) ≤ ENNReal.ofReal (Real.log n+3) * ∑ j, scalarRevenue (W j) := by
  have : ∀ j, IsProbabilityMeasure (W j) := hw.1
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  let R := ∑ i, scalarRevenue (W i)
  have hfin : R ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => revenue_finite (hreg i)
  have hp : 0 < R := by
    have hl : 0 < scalarRevenue (W j) := by
      obtain ⟨f, hscope,_⟩ := hreg j
      obtain ⟨l,_,hl,_,hls⟩ := support_left hscope
      have h0 : 0 < survival (W j) 0 := by linarith [tail_anti hscope hl]
      have hevent : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < survival (W j) x :=
        ((survival_calculus hscope).1.continuousAt.continuousWithinAt.tendsto).eventually (Ioi_mem_nhds h0)
      obtain ⟨x,hx,hx'⟩ := (hevent.and self_mem_nhdsWithin).exists
      have hx0 : 0 < x := hx'
      have h : ENNReal.ofReal (revenueCurve (W j) x) ≤ scalarRevenue (W j) := by
        rw [revenue_enn hscope hx0.le]
        exact le_iSup_of_le x (le_iSup_of_le hx0.le le_rfl)
      exact (ENNReal.ofReal_pos.mpr (show 0 < revenueCurve (W j) x from mul_pos hx0 hx)).trans_le h
    exact hl.trans_le (Finset.single_le_sum (f:=fun i => scalarRevenue (W i)) (fun _ _ => bot_le) (Finset.mem_univ j))
  let t := R.toReal
  have ht : 0 < t := ENNReal.toReal_pos hp.ne' hfin
  have htR : ENNReal.ofReal t = R := ENNReal.ofReal_toReal hfin
  have hc : (∑ i, coreMean (W i) t) ≤ R + R * ENNReal.ofReal (Real.log n) := by
    apply le_trans (Finset.sum_le_sum fun i _ => layer_bound (W i) (hw.2 i) ht hn)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply add_le_add _ le_rfl
    rw [← htR,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hn0 : 0 < n := by linarith
    rw [← mul_div_assoc,div_le_iff₀ hn0]
    nlinarith [mul_le_mul_of_nonneg_right hcard ht.le]
  have hb : (∑ i, tailProbability (W i) t) * R ≤ R := by
    rw [← htR,Finset.sum_mul]
    apply le_trans _ htR.ge
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact le_iSup_of_le t (le_iSup_of_le ht.le (mul_le_mul_right (measure_mono Set.Ioi_subset_Ici_self) _))
  apply le_trans (core_upper W hw t ht)
  change _ + _ * R ≤ _ * R
  rw [add_mul,one_mul,ENNReal.ofReal_add (Real.log_nonneg hn) (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]
  refine (add_le_add hc (add_le_add le_rfl hb)).trans ?_
  exact le_of_eq (by ring)

private lemma info_le {ι : Type} [Fintype ι] (F : Measure (Values ι)) : opt F ≤ optRel F := by
  classical
  refine iSup_le fun m => iSup_le fun hm => ?_
  have ha : Measurable m.allocation := hm.1.1.comp
    (measurable_id.subtype_mk (h := fun _ => Set.mem_univ _))
  let X (v : Values ι) := if dot v (1-m.allocation v) ≤ dot v (m.allocation v)
      then m.allocation v else 1-m.allocation v
  let Y (v : Values ι) : Values ι := if 0 ≤ ∑ i,v i then 1 else 0
  let A (v : Values ι) := if dot v (Y v) ≤ dot v (X v) then X v else Y v
  have hx : Measurable X := by
    unfold X dot
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ha (measurable_const.sub ha)
  have hy : Measurable Y := by
    unfold Y
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const
  have hmA : Measurable A := by
    unfold A dot
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) hx hy
  have he (v : Values ι) : dot v (A v) = binaryValue v (m.allocation v) := by
    have heX : dot v (X v) = max (dot v (m.allocation v)) (dot v (1-m.allocation v)) := by
      unfold X; split_ifs with h
      · exact (max_eq_left h).symm
      exact (max_eq_right (le_of_not_ge h)).symm
    have heY : dot v (Y v) = max (∑ i,v i) 0 := by
      unfold Y; split_ifs with h
      · rw [max_eq_left h]; simp [dot]
      rw [max_eq_right (le_of_not_ge h)]; simp [dot]
    rw [binaryValue,← heX,← heY]
    unfold A; split_ifs with h
    · exact (max_eq_left h).symm
    exact (max_eq_right (le_of_not_ge h)).symm
  have hle (v w : Values ι) : dot v (A w) ≤ binaryValue v (m.allocation w) := by
    unfold A X Y binaryValue
    split_ifs <;> simp [dot] <;> grind
  let d : DirectMechanism ι := ⟨A,m.price⟩
  have hd : RelaxedOn Set.univ d := by
    refine ⟨⟨hmA.comp measurable_subtype_coe,hm.1.2.1,?_⟩,?_,?_⟩
    · intro v hv
      refine ⟨(hm.1.2.2 v hv).1,fun i => ?_⟩
      have hk := (hm.1.2.2 v hv).2 i
      change A v i ∈ _
      unfold A X Y
      split_ifs <;> simp [Set.mem_Icc] at hk ⊢ <;> constructor <;> linarith [hk.1,hk.2]
    · intro v hv w hw
      change dot v (A w) - m.price w ≤ dot v (A v) - m.price v
      rw [he]
      exact (sub_le_sub_right (hle v w) _).trans (hm.2.2 v hv w hw)
    · intro v hv
      change _ ≤ dot v (A v) - m.price v
      rw [he]; exact hm.2.1 v hv
  exact le_iSup_of_le d (le_iSup_of_le hd le_rfl)

theorem solution {Q : ℕ} (F : Marginals (Fin Q)) (S : Finset (Fin Q))
    (hF : RegularOrthant F S) :
    opt (productLaw F) ≤
      ENNReal.ofReal (8 * (Real.log ((Q : ℝ) - 1) + 3)) * sRevBoth (productLaw F) := by
  classical
  let T := Finset.univ \ S
  have hprob := hF.1.1
  have hs : signWeight F S = 1 := by
    apply Finset.prod_eq_one
    intro i _; split_ifs with h
    · exact hF.1.2.2.2.1 i h
    · exact hF.1.2.2.2.2 i h
  have hz (i : Fin Q) : F i {0} = 0 := by
    have := hprob i
    by_cases hi : i ∈ S
    · exact measure_mono_null (show ({0}:Set ℝ) ⊆ (Set.Ioi 0)ᶜ by simp)
        ((prob_compl_eq_zero_iff measurableSet_Ioi).mpr (hF.1.2.2.2.1 i hi))
    exact measure_mono_null (show ({0}:Set ℝ) ⊆ (Set.Iio 0)ᶜ by simp)
      ((prob_compl_eq_zero_iff measurableSet_Iio).mpr (hF.1.2.2.2.2 i hi))
  have hl := (info_le _).trans ((orth_relax F hprob hz).2.2 S hs)
  obtain ⟨hp,hn⟩ := side_controls F hprob S (by rw [hs]; exact one_ne_zero)
  obtain ⟨i,hi⟩ := hF.1.2.1
  obtain ⟨j,hj⟩ := hF.1.2.2.1
  have : Nonempty S := ⟨⟨i,hi⟩⟩
  have : Nonempty T := ⟨⟨j,hj⟩⟩
  have hs' : S.card < Q := by simpa using Finset.card_lt_univ_of_notMem (Finset.mem_sdiff.mp hj).2
  have ht' : T.card < Q := by
    simpa using Finset.card_lt_univ_of_notMem (show i ∉ T by simp [T,hi])
  have hq : (1:ℝ) ≤ (Q:ℝ)-1 := by
    have h : 2 ≤ Q := by have := Finset.card_pos.mpr hF.1.2.1; omega
    linarith [show (2:ℝ) ≤ Q from by exact_mod_cast h]
  let c := ENNReal.ofReal (Real.log (Q-1:ℝ)+3)
  have hpos : positiveClassical F S ≤ c * aBar F S := by
    have hcard : (Fintype.card S:ℝ) ≤ (Q:ℝ)-1 := by
      rw [Fintype.card_coe]; linarith [show (S.card:ℝ) + 1 ≤ Q from by exact_mod_cast hs']
    have h := block_bound _ hp (fun i => hF.2.1 _ i.property) hq hcard
    rw [aBar,Finset.sum_subtype S (p:=fun i => i ∈ S) (by simp)]
    exact h
  have hneg : negativeClassical F S ≤ c * bBar F S := by
    have hcard : (Fintype.card T:ℝ) ≤ (Q:ℝ)-1 := by
      rw [Fintype.card_coe]; linarith [show (T.card:ℝ) + 1 ≤ Q from by exact_mod_cast ht']
    have h := block_bound _ hn (fun i => hF.2.2 _ (Finset.mem_sdiff.mp i.property).2) hq hcard
    rw [bBar,Finset.sum_subtype T (p:=fun i => i ∈ T) (by simp)]
    exact h
  have hb : min (positiveClassical F S) (negativeClassical F S) ≤ c * min (aBar F S) (bBar F S) := by
    rcases le_total (aBar F S) (bBar F S) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans hpos
    rw [min_eq_right h]; exact (min_le_right _ _).trans hneg
  refine (hl.trans hb).trans ((mul_le_mul_right (side_bound F S hF) c).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  norm_num only [ENNReal.ofReal_ofNat]
  unfold c
  exact le_of_eq (by ring)
