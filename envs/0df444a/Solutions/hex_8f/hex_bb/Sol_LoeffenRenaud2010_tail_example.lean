-- Prove2me | solution 1 for LoeffenRenaud2010.tail_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T01:37:13.53091+00:00
-- url     : https://prove2.me/submissions/d13a3ce8-76c9-4b20-9e2b-f341e937db6a

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace LoeffenRenaud2010

private lemma integral_exp_neg_mul_Ioi (c b x : ℝ) (hb : 0 < b) :
    ∫ u in Ioi x, b * Real.exp (c - b * u) = Real.exp (c - b * x) := by
  have hderiv : ∀ u ∈ Ici x,
      HasDerivAt (fun t : ℝ => -Real.exp (c - b * t)) (b * Real.exp (c - b * u)) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ => c - b * t) (-b) u := by
      have := ((hasDerivAt_id u).const_mul b).const_sub c
      simpa using this
    have hd2 := hd1.exp.neg
    exact hd2.congr_deriv (by ring)
  have htend : Tendsto (fun t : ℝ => -Real.exp (c - b * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => c - b * t) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ => b * t) atTop atTop :=
        Tendsto.const_mul_atTop hb tendsto_id
      have h2 : Tendsto (fun t : ℝ => -(b * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h1
      simpa [sub_eq_add_neg, add_comm] using h2.atBot_add tendsto_const_nhds
    have hexp : Tendsto (fun t : ℝ => Real.exp (c - b * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.neg
  have hint : IntegrableOn (fun u : ℝ => b * Real.exp (c - b * u)) (Ioi x) volume := by
    have hbase : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Ioi x) volume :=
      integrableOn_exp_mul_Ioi (by linarith) x
    have heq : (fun u : ℝ => b * Real.exp (c - b * u)) =
        fun u => (b * Real.exp c) * Real.exp (-b * u) := by
      ext u; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    exact hbase.const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using h

private lemma integral_exp_sub_Ioc (c a b : ℝ) (hab : a ≤ b) :
    ∫ u in Ioc a b, Real.exp (c - u) = Real.exp (c - a) - Real.exp (c - b) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (c - t)) (Real.exp (c - u)) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ => c - t) (-1) u := (hasDerivAt_id u).const_sub c
    have hd2 := hd1.exp.neg
    exact hd2.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (c - u)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma eq_on_Ioo_of_continuous_of_ae_eq {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Ioo a b) := by
  intro x hx
  by_contra hne
  have hopen : IsOpen {u ∈ Ioo a b | f u ≠ g u} := by
    have hcont : ContinuousOn (fun u => f u - g u) (Ioo a b) := hf.sub hg
    have hset : {u ∈ Ioo a b | f u ≠ g u} = Ioo a b ∩ (fun u => f u - g u) ⁻¹' {y : ℝ | y ≠ 0} := by
      ext u; simp [sub_ne_zero]
    rw [hset]
    exact hcont.isOpen_inter_preimage isOpen_Ioo (isClosed_singleton.isOpen_compl)
  have hpos : 0 < volume {u ∈ Ioo a b | f u ≠ g u} :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  have hzero : volume {u ∈ Ioo a b | f u ≠ g u} = 0 := by
    have h := ae_iff.mp hae
    rw [Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet] at h
    have e : {u ∈ Ioo a b | f u ≠ g u} = {x | ¬ f x = g x} ∩ Ioo a b := by
      ext u; simp only [mem_setOf_eq, mem_inter_iff]; tauto
    rw [e]; exact h
  exact (ne_of_gt hpos) hzero

end LoeffenRenaud2010

theorem solution :
    ∀ l : ℝ, 0 < l → l < 1 →
      let a := 1/(1-l)
      let T := fun x : ℝ => if x < a then Real.exp (2-x) else Real.exp (1-l*x)
      let p := fun x : ℝ => if x < a then Real.exp (2-x) else l*Real.exp (1-l*x)
      let ν := volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (p (-y)) else 0)
      LoeffenRenaud2010.LogConvex T ∧
      (∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν) < ⊤ ∧
      ν (Ici (0 : ℝ)) = 0 ∧
      (∀ x > (0 : ℝ), LoeffenRenaud2010.jumpTail ν x = T x) ∧
      ¬ (∃ g : ℝ → ℝ, LoeffenRenaud2010.LogConvex g ∧
        Measurable (fun y : ℝ => if 0 < y then g y else 0) ∧
        ν = volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (g (-y)) else 0)) := by
  intro l hl0 hl1
  dsimp only
  set a : ℝ := 1 / (1 - l)
  let T : ℝ → ℝ := fun x => if x < a then Real.exp (2 - x) else Real.exp (1 - l * x)
  let p : ℝ → ℝ := fun x => if x < a then Real.exp (2 - x) else l * Real.exp (1 - l * x)
  let dν : ℝ → ℝ≥0∞ := fun y => if y < 0 then ENNReal.ofReal (p (-y)) else 0
  let ν : Measure ℝ := volume.withDensity dν
  have h1ml : 0 < 1 - l := by linarith
  have ha_gt1 : 1 < a := by
    dsimp only [a]; rw [one_lt_div h1ml]; linarith
  have ha_pos : 0 < a := by linarith
  have ha_eq : 2 - a = 1 - l * a := by
    dsimp only [a]; field_simp [ne_of_gt h1ml]; ring
  have hp_pos : ∀ x : ℝ, 0 < p x := by
    intro x; dsimp only [p]; split_ifs <;> positivity
  have hp_meas : Measurable p := by
    dsimp only [p]
    exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
  have hdν_meas : Measurable dν := by
    dsimp only [dν]
    exact Measurable.ite measurableSet_Iio (hp_meas.comp measurable_neg).ennreal_ofReal measurable_const
  -- Key integral identity: ∫ u in Ioi x, p u = T x for all x ≥ 0
  have hint_p_Ioi : ∀ x : ℝ, IntegrableOn p (Ioi x) volume ∧ ∫ u in Ioi x, p u = T x := by
    intro x
    by_cases hxa : x < a
    · have h1 : IntegrableOn (fun u => Real.exp (2 - u)) (Ioc x a) volume :=
        (Continuous.intervalIntegrable (by fun_prop) x a).1
      have h2 : IntegrableOn (fun u => l * Real.exp (1 - l * u)) (Ioi a) volume := by
        have hbase := integrableOn_exp_mul_Ioi (by linarith : -l < 0) a
        have heq : (fun u => l * Real.exp (1 - l * u)) =
            fun u => (l * Real.exp 1) * Real.exp (-l * u) := by
          ext u; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq]; exact hbase.const_mul _
      have hunion : Ioi x = Ioc x a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi (le_of_lt hxa)).symm
      have hdisj : Disjoint (Ioc x a) (Ioi a) := Ioc_disjoint_Ioi_same
      have hp_eq_Ioc : EqOn p (fun u => Real.exp (2 - u)) (Ioo x a) := by
        intro u hu; dsimp only [p]; rw [if_pos hu.2]
      have hp_ae_Ioc : p =ᵐ[volume.restrict (Ioc x a)] (fun u => Real.exp (2 - u)) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hp_eq_Ioc)
      have hp_eq_Ioi : EqOn p (fun u => l * Real.exp (1 - l * u)) (Ioi a) := by
        intro u hu; dsimp only [p]; rw [if_neg (not_lt.mpr (le_of_lt hu))]
      have hp_ae_Ioi : p =ᵐ[volume.restrict (Ioi a)] (fun u => l * Real.exp (1 - l * u)) :=
        (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hp_eq_Ioi)
      have hint_Ioc : IntegrableOn p (Ioc x a) volume := h1.congr_fun_ae hp_ae_Ioc.symm
      have hint_Ioi : IntegrableOn p (Ioi a) volume := h2.congr_fun_ae hp_ae_Ioi.symm
      refine ⟨hunion ▸ hint_Ioc.union hint_Ioi, ?_⟩
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi,
        integral_congr_ae hp_ae_Ioc,
        integral_congr_ae hp_ae_Ioi,
        LoeffenRenaud2010.integral_exp_sub_Ioc 2 x a (le_of_lt hxa),
        LoeffenRenaud2010.integral_exp_neg_mul_Ioi 1 l a hl0, ha_eq]
      dsimp only [T]; rw [if_pos hxa]; ring
    · push Not at hxa
      have h2 : IntegrableOn (fun u => l * Real.exp (1 - l * u)) (Ioi x) volume := by
        have hbase := integrableOn_exp_mul_Ioi (by linarith : -l < 0) x
        have heq : (fun u => l * Real.exp (1 - l * u)) =
            fun u => (l * Real.exp 1) * Real.exp (-l * u) := by
          ext u; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq]; exact hbase.const_mul _
      have hp_eq : EqOn p (fun u => l * Real.exp (1 - l * u)) (Ioi x) := by
        intro u hu; dsimp only [p]
        rw [if_neg (not_lt.mpr (le_trans hxa (le_of_lt hu)))]
      have hp_ae : p =ᵐ[volume.restrict (Ioi x)] (fun u => l * Real.exp (1 - l * u)) :=
        (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hp_eq)
      refine ⟨h2.congr_fun_ae hp_ae.symm, ?_⟩
      rw [integral_congr_ae hp_ae,
        LoeffenRenaud2010.integral_exp_neg_mul_Ioi 1 l x hl0]
      dsimp only [T]; rw [if_neg (not_lt.mpr hxa)]
  -- Compute ν (Iio (-x)) = ENNReal.ofReal (T x) for every x ≥ 0
  have hν_Iio : ∀ x : ℝ, 0 ≤ x → ν (Iio (-x)) = ENNReal.ofReal (T x) := by
    intro x hx
    dsimp only [ν]
    rw [withDensity_apply _ measurableSet_Iio]
    have hdν_eq : ∀ y ∈ Iio (-x), dν y = ENNReal.ofReal (p (-y)) := by
      intro y hy
      dsimp only [dν]
      have hy0 : y < 0 := lt_of_lt_of_le hy (by linarith)
      rw [if_pos hy0]
    rw [setLIntegral_congr_fun measurableSet_Iio hdν_eq]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ioi x = Iio (-x) := by ext y; simp [lt_neg]
    have hneg_int : ∫⁻ y in Iio (-x), ENNReal.ofReal (p (-y)) ∂volume =
        ∫⁻ u in Ioi x, ENNReal.ofReal (p u) ∂volume := by
      have := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun u => ENNReal.ofReal (p u)) (Ioi x)
      rw [hpre] at this; exact this
    rw [hneg_int]
    have ⟨hint_x, hval_x⟩ := hint_p_Ioi x
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_of_all _ fun u => le_of_lt (hp_pos u)), hval_x]
  -- Conjunct 3: ν (Ici 0) = 0
  have hν_Ici : ν (Ici (0 : ℝ)) = 0 := by
    dsimp only [ν]
    rw [withDensity_apply _ measurableSet_Ici]
    have h0 : ∀ y ∈ Ici (0 : ℝ), dν y = 0 := by
      intro y hy; dsimp only [dν]; rw [if_neg (not_lt.mpr hy)]
    rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]
  -- ν Set.univ < ⊤
  have hν_univ_lt : ν Set.univ < ⊤ := by
    have hunion : (Set.univ : Set ℝ) = Iio 0 ∪ Ici 0 := (Iio_union_Ici).symm
    rw [hunion, measure_union (Iio_disjoint_Ici (le_refl 0)) measurableSet_Ici, hν_Ici, add_zero]
    have h0 := hν_Iio 0 le_rfl
    rw [neg_zero] at h0
    rw [h0]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_, ?_, hν_Ici, ?_, ?_⟩
  · -- Conjunct 1: LogConvex T
    right
    refine ⟨fun x _ => by dsimp only [T]; split_ifs <;> positivity, ?_⟩
    have hlog : (fun x : ℝ => Real.log (T x)) = fun x => max (2 - x) (1 - l * x) := by
      ext x
      dsimp only [T]
      by_cases hxa : x < a
      · rw [if_pos hxa, Real.log_exp, max_eq_left]
        have h1 : (1 - l) * x < 1 := by
          have : x < 1 / (1 - l) := hxa
          have := (lt_div_iff₀ h1ml).mp this
          linarith
        linarith
      · push Not at hxa
        rw [if_neg (not_lt.mpr hxa), Real.log_exp, max_eq_right]
        have h1 : 1 ≤ (1 - l) * x := by
          have : 1 / (1 - l) ≤ x := hxa
          have := (div_le_iff₀ h1ml).mp this
          linarith
        linarith
    rw [hlog]
    have hc1 : ConvexOn ℝ (Ioi 0) (fun x : ℝ => 2 - x) :=
      (convexOn_const 2 (convex_Ioi 0)).sub (concaveOn_id (convex_Ioi 0))
    have hc2 : ConvexOn ℝ (Ioi 0) (fun x : ℝ => 1 - l * x) :=
      (convexOn_const 1 (convex_Ioi 0)).sub
        ((concaveOn_id (convex_Ioi 0)).smul (le_of_lt hl0))
    exact hc1.sup hc2
  · -- Conjunct 2: ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤
    have hle : (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_mono fun y => ?_
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
    rw [lintegral_const, one_mul] at hle
    exact lt_of_le_of_lt hle hν_univ_lt
  · -- Conjunct 4: ∀ x > 0, jumpTail ν x = T x
    intro x hx
    unfold LoeffenRenaud2010.jumpTail
    rw [hν_Iio x (le_of_lt hx), ENNReal.toReal_ofReal]
    dsimp only [T]; split_ifs <;> positivity
  · -- Conjunct 5: no LogConvex density g for ν
    rintro ⟨g, hg_lc, hg_meas, hν_eq⟩
    let dg : ℝ → ℝ≥0∞ := fun y => if y < 0 then ENNReal.ofReal (g (-y)) else 0
    have hdg_meas : Measurable dg := by
      have hpos_eq : (fun y : ℝ => if y < 0 then ENNReal.ofReal (g (-y)) else 0) =
          fun y => ENNReal.ofReal (if 0 < -y then g (-y) else 0) := by
        ext y
        by_cases hy : y < 0
        · rw [if_pos hy, if_pos (neg_pos.mpr hy)]
        · rw [if_neg hy, if_neg (by linarith : ¬ 0 < -y), ENNReal.ofReal_zero]
      change Measurable (fun y : ℝ => if y < 0 then ENNReal.ofReal (g (-y)) else 0)
      rw [hpos_eq]
      exact (hg_meas.comp measurable_neg).ennreal_ofReal
    -- Equal finite withDensity measures have a.e. equal densities
    haveI : SigmaFinite ν := by
      haveI : IsFiniteMeasure ν := ⟨hν_univ_lt⟩
      infer_instance
    have hae_d : dν =ᵐ[volume] dg := by
      have h1 : volume.withDensity dν = volume.withDensity dg := hν_eq
      exact (withDensity_eq_iff_of_sigmaFinite hdν_meas.aemeasurable hdg_meas.aemeasurable).mp h1
    -- Translate to x > 0 via negation
    have hae_pos : (fun x : ℝ => ENNReal.ofReal (p x)) =ᵐ[volume.restrict (Ioi 0)]
        fun x : ℝ => ENNReal.ofReal (g x) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hae_neg : (fun x : ℝ => dν (-x)) =ᵐ[volume] fun x : ℝ => dg (-x) :=
        hmp.quasiMeasurePreserving.ae_eq_comp hae_d
      have hae_r : (fun x : ℝ => dν (-x)) =ᵐ[volume.restrict (Ioi 0)] fun x : ℝ => dg (-x) :=
        ae_restrict_of_ae hae_neg
      filter_upwards [hae_r, self_mem_ae_restrict measurableSet_Ioi] with x hx hx0
      have hneg0 : -x < 0 := neg_lt_zero.mpr hx0
      simpa [dν, dg, hneg0] using hx
    -- g cannot be identically 0 on Ioi 0
    rcases hg_lc with hg0 | ⟨hg_pos, hg_conv⟩
    · have hae_zero : (fun x : ℝ => ENNReal.ofReal (p x)) =ᵐ[volume.restrict (Ioi 0)]
          fun _ => (0 : ℝ≥0∞) := by
        filter_upwards [hae_pos, self_mem_ae_restrict measurableSet_Ioi] with x hx hx0
        rw [hx, hg0 x hx0, ENNReal.ofReal_zero]
      have h1_pos : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by
        rw [Real.volume_Ioo]; simp
      have h1_zero : volume (Ioo (0 : ℝ) 1) = 0 := by
        have hsub : Ioo (0 : ℝ) 1 ⊆ {x | x ∈ Ioi (0 : ℝ) ∧ ENNReal.ofReal (p x) ≠ 0} := by
          intro x hx
          exact ⟨hx.1, by simp [hp_pos x]⟩
        have hnull : volume.restrict (Ioi 0) {x | ENNReal.ofReal (p x) ≠ 0} = 0 :=
          ae_iff.mp hae_zero
        rw [Measure.restrict_apply' measurableSet_Ioi] at hnull
        have hle := measure_mono (μ := (volume : Measure ℝ)) hsub
        have heq : {x : ℝ | ENNReal.ofReal (p x) ≠ 0} ∩ Ioi 0 =
            {x : ℝ | x ∈ Ioi 0 ∧ ENNReal.ofReal (p x) ≠ 0} := by ext x; simp [and_comm]
        rw [heq] at hnull
        exact le_antisymm (hle.trans (le_of_eq hnull)) bot_le
      exact (ne_of_gt h1_pos) h1_zero
    · -- g > 0 on Ioi 0 and log ∘ g is convex on open Ioi 0, hence g is continuous on Ioi 0
      have hg_cont : ContinuousOn g (Ioi 0) := by
        have hlog_cont : ContinuousOn (fun x => Real.log (g x)) (Ioi 0) :=
          hg_conv.continuousOn isOpen_Ioi
        have hexp_cont : ContinuousOn (fun x => Real.exp (Real.log (g x))) (Ioi 0) :=
          Real.continuous_exp.comp_continuousOn hlog_cont
        refine hexp_cont.congr fun x hx => ?_
        exact (Real.exp_log (hg_pos x hx)).symm
      -- Real-valued a.e. equality on Ioi 0
      have hae_real : p =ᵐ[volume.restrict (Ioi 0)] g := by
        filter_upwards [hae_pos, self_mem_ae_restrict measurableSet_Ioi] with x hx hx0
        exact (ENNReal.ofReal_eq_ofReal_iff (le_of_lt (hp_pos x)) (le_of_lt (hg_pos x hx0))).mp hx
      -- On Ioo 0 a, g = exp (2 - ·) everywhere
      have heq_left : EqOn (fun x => Real.exp (2 - x)) g (Ioo 0 a) := by
        refine LoeffenRenaud2010.eq_on_Ioo_of_continuous_of_ae_eq
          (by fun_prop : Continuous fun x : ℝ => Real.exp (2 - x)).continuousOn
          (hg_cont.mono Ioo_subset_Ioi_self) ?_
        have hsub : Measure.restrict volume (Ioo 0 a) ≤ Measure.restrict volume (Ioi 0) :=
          Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
        have hae1 : p =ᵐ[volume.restrict (Ioo 0 a)] g := Filter.Eventually.filter_mono (ae_mono hsub) hae_real
        filter_upwards [hae1, self_mem_ae_restrict measurableSet_Ioo] with x hx hx_mem
        have hpx : p x = Real.exp (2 - x) := by dsimp only [p]; rw [if_pos hx_mem.2]
        rwa [← hpx]
      -- On Ioo a (a + 1), g = l * exp (1 - l * ·) everywhere
      have heq_right : EqOn (fun x => l * Real.exp (1 - l * x)) g (Ioo a (a + 1)) := by
        have hsubI : Ioo a (a + 1) ⊆ Ioi 0 := fun x hx => lt_trans ha_pos hx.1
        refine LoeffenRenaud2010.eq_on_Ioo_of_continuous_of_ae_eq
          (by fun_prop : Continuous fun x : ℝ => l * Real.exp (1 - l * x)).continuousOn
          (hg_cont.mono hsubI) ?_
        have hsub : Measure.restrict volume (Ioo a (a + 1)) ≤ Measure.restrict volume (Ioi 0) :=
          Measure.restrict_mono hsubI le_rfl
        have hae1 : p =ᵐ[volume.restrict (Ioo a (a + 1))] g := Filter.Eventually.filter_mono (ae_mono hsub) hae_real
        filter_upwards [hae1, self_mem_ae_restrict measurableSet_Ioo] with x hx hx_mem
        have hpx : p x = l * Real.exp (1 - l * x) := by
          dsimp only [p]; rw [if_neg (not_lt.mpr (le_of_lt hx_mem.1))]
        rwa [← hpx]
      -- Take left and right limits at a using continuity of g at a
      have hga_cont : ContinuousAt g a := hg_cont.continuousAt (Ioi_mem_nhds ha_pos)
      have hlim_left : g a = Real.exp (2 - a) := by
        have htend_seq : Tendsto (fun k : ℕ => a - a / (k + 2 : ℝ)) atTop (𝓝 a) := by
          have h0 : Tendsto (fun k : ℕ => a / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        have h1 : Tendsto (fun k : ℕ => g (a - a / (k + 2 : ℝ))) atTop (𝓝 (g a)) :=
          hga_cont.tendsto.comp htend_seq
        have h2 : Tendsto (fun k : ℕ => Real.exp (2 - (a - a / (k + 2 : ℝ)))) atTop
            (𝓝 (Real.exp (2 - a))) :=
          ((by fun_prop : Continuous fun x : ℝ => Real.exp (2 - x)).continuousAt).tendsto.comp
            htend_seq
        have heq_seq : ∀ k : ℕ, Real.exp (2 - (a - a / (k + 2 : ℝ))) =
            g (a - a / (k + 2 : ℝ)) := by
          intro k
          refine heq_left ⟨?_, ?_⟩
          · have hgt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hlt : a / ((k : ℝ) + 2) < a := div_lt_self ha_pos hgt
            linarith
          · have hpos : 0 < a / ((k : ℝ) + 2) := by positivity
            linarith
        simp_rw [heq_seq] at h2
        exact tendsto_nhds_unique h1 h2
      have hlim_right : g a = l * Real.exp (1 - l * a) := by
        have htend_seq : Tendsto (fun k : ℕ => a + 1 / (k + 2 : ℝ)) atTop (𝓝 a) := by
          have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have h1 : Tendsto (fun k : ℕ => g (a + 1 / (k + 2 : ℝ))) atTop (𝓝 (g a)) :=
          hga_cont.tendsto.comp htend_seq
        have h2 : Tendsto (fun k : ℕ => l * Real.exp (1 - l * (a + 1 / (k + 2 : ℝ)))) atTop
            (𝓝 (l * Real.exp (1 - l * a))) :=
          ((by fun_prop : Continuous fun x : ℝ => l * Real.exp (1 - l * x)).continuousAt).tendsto.comp
            htend_seq
        have heq_seq : ∀ k : ℕ, l * Real.exp (1 - l * (a + 1 / (k + 2 : ℝ))) =
            g (a + 1 / (k + 2 : ℝ)) := by
          intro k
          refine heq_right ⟨?_, ?_⟩
          · have hpos : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
            linarith
          · have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
              rw [div_lt_one (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) k]
            linarith
        simp_rw [heq_seq] at h2
        exact tendsto_nhds_unique h1 h2
      rw [hlim_left, ← ha_eq] at hlim_right
      have hexp_pos : 0 < Real.exp (2 - a) := Real.exp_pos _
      nlinarith
