-- Prove2me | solution 1 for IndependentInfoPricing.Main.distributing_minimum
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:55.826211+00:00
-- url     : https://prove2.me/submissions/03e2c292-c5e0-4132-8a6e-7676e8ef2408

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main
open Filter Topology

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

private lemma probability_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L : Set ℝ} (hl : D L ≠ 0) :
    IsProbabilityMeasure (conditionalLaw D L) := by
  constructor
  rw [conditionalLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hl (measure_ne_top D L)]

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

theorem solution {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F)
    (Θ t : ℝ) (hΘ : 0 < Θ) (ht : 0 < t) (S : Finset (Fin Q)) (hS : signWeight F S ≠ 0) :
    min (positiveClassical F S) (negativeClassical F S) ≤
      uPlus F Θ S + (1 + tailsPlus F Θ S) * phiMinus F t S +
      (1 + tailsPlus F Θ S) * (1 + tailsMinus F t S) * phi F S := by
  exact conditional_control F hF.1 Θ t hΘ ht S hS
