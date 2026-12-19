-- Prove2me | solution 1 for DynThreshRD.undersmoothed_coverage
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:05.458633+00:00
-- url     : https://prove2.me/submissions/b13ecb3f-80b8-4fbb-9cf2-dded83a22ccc

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Preorder DynThreshRD Asymptotics
open scoped Topology ENNReal

noncomputable section

private def amp (z : EReal) : ℝ := if z.toReal = 0 then 1 else min 1 (z.toReal ^ 2)

private lemma amp_pos (z : EReal) : 0 < amp z := by
  unfold amp
  split
  · exact zero_lt_one
  · rename_i h
    exact lt_min zero_lt_one (sq_pos_of_ne_zero h)

private lemma amp_le (z : EReal) : amp z ≤ 1 := by
  unfold amp; split <;> [exact le_rfl; exact min_le_left _ _]

private lemma amp_meas : Measurable amp := by
  unfold amp
  exact Measurable.ite (measurableSet_eq_fun measurable_ereal_toReal measurable_const)
    measurable_const (measurable_const.min (measurable_ereal_toReal.pow_const _))

private def py (z : EReal) : Measure ℝ :=
  ENNReal.ofReal (amp z ^ 2 / 2) • Measure.dirac (amp z)⁻¹ +
  ENNReal.ofReal (amp z ^ 2 / 2) • Measure.dirac (-(amp z)⁻¹) +
  ENNReal.ofReal (1 - amp z ^ 2) • Measure.dirac 0

private lemma py_meas : Measurable py := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have h : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hB
  have ha := amp_meas
  simp only [py, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  fun_prop

private instance py_prob (z : EReal) : IsProbabilityMeasure (py z) := by
  constructor
  have h : 0 ≤ 1-amp z^2 := sub_nonneg.mpr (pow_le_one₀ (amp_pos z).le (amp_le z))
  have h' : 0 ≤ amp z ^ 2 / 2 := by positivity
  simp only [py, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add h' h', ← ENNReal.ofReal_add (add_nonneg h' h') h]
  rw [show amp z^2/2 + amp z^2/2 + (1-amp z^2) = 1 by ring, ENNReal.ofReal_one]

private lemma py_integral (z : EReal) (g : ℝ → ℝ) :
    (∫ y, g y ∂py z) = (amp z ^ 2 / 2) * g (amp z)⁻¹ + (amp z ^ 2 / 2) * g (-(amp z)⁻¹) +
      (1 - amp z ^ 2) * g 0 := by
  have h (r x : ℝ) : Integrable g (ENNReal.ofReal r • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have h0 : 0 ≤ 1-amp z^2 := sub_nonneg.mpr (pow_le_one₀ (amp_pos z).le (amp_le z))
  unfold py
  rw [integral_add_measure ((h _ _).add_measure (h _ _)) (h _ _), integral_add_measure (h _ _) (h _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (show 0 ≤ amp z ^ 2 / 2 by positivity)]

private lemma py_second (z : EReal) : (∫⁻ y, ENNReal.ofReal (y^2) ∂py z) = 1 := by
  have h0 : 0 ≤ amp z^2/2 := by positivity
  simp only [py, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    neg_sq, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, mul_zero, add_zero]
  rw [← add_mul, ← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_mul (add_nonneg h0 h0)]
  have hp := (amp_pos z).ne'
  rw [show (amp z^2/2 + amp z^2/2) * ((amp z)⁻¹)^2 = 1 by field_simp; ring, ENNReal.ofReal_one]

private def domain : Set ℝ := Set.Icc (-1) 1
private def score : Measure EReal :=
  (ENNReal.ofReal (1/2) • volume.restrict domain).map Real.toEReal

private instance score_prob : IsProbabilityMeasure score := by
  constructor
  rw [score, Measure.map_apply EReal.measurableEmbedding_coe.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, domain, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma score_top : score {⊤} = 0 := by
  rw [score, Measure.map_apply EReal.measurableEmbedding_coe.measurable (measurableSet_singleton _)]
  have he : Real.toEReal ⁻¹' {⊤} = ∅ := by ext; simp
  rw [he, measure_empty]

private lemma score_nz : ∀ᵐ z ∂score, z.toReal ≠ 0 := by
  have h : MeasurableSet {z : EReal | z.toReal ≠ 0} :=
    (measurableSet_eq_fun measurable_ereal_toReal measurable_const).compl
  rw [score, ae_map_iff EReal.measurableEmbedding_coe.measurable.aemeasurable h, ae_iff]
  simp only [EReal.toReal_coe, ne_eq, not_not, Measure.smul_apply, smul_eq_mul]
  have hz : (volume.restrict domain) {x : ℝ | x = 0} = 0 :=
    measure_singleton (0:ℝ)
  rw [hz, mul_zero]

private def spike : Model where
  kZ t := Kernel.const (PHist t) score
  kY t := ⟨fun p => py p.2.1, py_meas.comp (measurable_fst.comp measurable_snd)⟩
  markovZ _ := by infer_instance
  markovY _ := ⟨fun p => py_prob p.2.1⟩
  noTop _ _ := score_top

open scoped Classical

private def den (_t : ℕ) (_s : PHist _t) (x : ℝ) : ℝ := if x ∈ domain then 1/2 else 0

private lemma score_density : IsRunningDensity spike 0 den := by
  intro t _ s
  have hd : MeasurableSet domain := measurableSet_Icc
  constructor
  · intro z; unfold den; split <;> norm_num
  intro B hB
  change score (Real.toEReal '' B) = _
  have e : (fun z => ENNReal.ofReal (den t s z)) = domain.indicator (fun _ => ENNReal.ofReal (1/2)) := by
    funext z; by_cases hz : z ∈ domain <;> simp [den, hz]
  rw [score, Measure.map_apply EReal.measurableEmbedding_coe.measurable
    (EReal.measurableEmbedding_coe.measurableSet_image' hB),
    Set.preimage_image_eq _ EReal.measurableEmbedding_coe.injective,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
    e, lintegral_indicator_const hd, Measure.restrict_apply hd, Set.inter_comm]

private lemma first_law : (law spike 0).map (fun ω => ω 1) = stepKernel spike 0 0 default := by
  rw [law, Kernel.trajMeasure, Measure.map_dirac, Measure.dirac_bind (Kernel.measurable _)]
  have he := Kernel.map_traj_succ_self (X := fun _ => Obs) (κ := trajKernel spike 0) (a := 0)
  rw [← Kernel.map_apply _ (measurable_pi_apply 1)]
  change ((Kernel.traj (X := fun _ => Obs) (trajKernel spike 0) 0).map (fun x => x (0+1))) _ = _
  rw [he, trajKernel, Kernel.comap_apply]
  congr 1

private lemma first_int {F : Obs → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (ω 1) ∂law spike 0) = ∫⁻ z, ∫⁻ y, F (z, thr 0 z, y) ∂py z ∂score := by
  rw [← lintegral_map hF (measurable_pi_apply 1), first_law, stepKernel,
    Kernel.lintegral_map _ (measurable_obsOf _) _ hF]
  exact Kernel.lintegral_compProd _ _ _ (hF.comp (measurable_obsOf 0))

private lemma forced_first (s : PHist 0) (z : EReal) (a : Bool) :
    (forcedLaw spike 0 0 s z a).map (fun ω => ω 1) = (py z).map (fun y => (z,a,y)) := by
  let x := fun y : ℝ => liftHist 1 (Fin.snoc s (z,a,y))
  have hx : Measurable x := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i.1 = 0
    · simp only [x, liftHist, dif_pos h]; exact measurable_const
    · have he (j : Fin 1) : Measurable (fun y : ℝ => (Fin.snoc s (z,a,y) : PHist 1) j) := by
        rw [Subsingleton.elim j (Fin.last 0)]; simp only [Fin.snoc_last]; fun_prop
      simp only [x, liftHist, dif_neg h]; exact he _
  have hm : Measurable (fun y : ℝ => contLaw spike 0 1 (Fin.snoc s (z,a,y))) :=
    (Kernel.measurable (Kernel.traj (X := fun _ => Obs) (trajKernel spike 0) 1)).comp hx
  have he (y : ℝ) : (contLaw spike 0 1 (Fin.snoc s (z,a,y))).map (fun ω => ω 1) =
      Measure.dirac (z,a,y) := by
    let j : Iic 1 := ⟨1, mem_Iic.mpr le_rfl⟩
    have hp : (fun ω : ℕ → Obs => ω 1) = (fun p : Iic 1 → Obs => p j) ∘
        frestrictLe (π := fun _ : ℕ => Obs) 1 := rfl
    rw [hp, ← Measure.map_map (show Measurable (fun p : Iic 1 → Obs => p j) from measurable_pi_apply _)
      (measurable_frestrictLe (X := fun _ : ℕ => Obs) 1), contLaw, Kernel.traj_map_frestrictLe_apply,
      Kernel.partialTraj_self, Kernel.id_apply, Measure.map_dirac]
    congr 1
  ext B hB
  rw [Measure.map_apply (measurable_pi_apply 1) hB, forcedLaw,
    Measure.bind_apply ((measurable_pi_apply 1) hB) hm.aemeasurable]
  have hpr : Measurable (fun ω : ℕ → Obs => ω 1) := measurable_pi_apply _
  simp_rw [← Measure.map_apply hpr hB, he, Measure.dirac_apply' _ hB]
  rw [← lintegral_map (show Measurable (B.indicator (1 : Obs → ℝ≥0∞)) from measurable_const.indicator hB)
    (show Measurable (fun y : ℝ => (z,a,y)) by fun_prop), lintegral_indicator_one hB]
  rfl

private lemma first_F (s : PHist 0) (z : EReal) (a : Bool) {F : Obs → ℝ} (hF : Measurable F) :
    (∫ ω, F (ω 1) ∂forcedLaw spike 0 0 s z a) = ∫ y, F (z,a,y) ∂py z := by
  rw [← integral_map (measurable_pi_apply 1).aemeasurable hF.aestronglyMeasurable,
    forced_first, integral_map (by fun_prop) hF.aestronglyMeasurable]

private lemma first_F' (s : PHist 0) (z : EReal) (a : Bool) {F : Obs → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (ω 1) ∂forcedLaw spike 0 0 s z a) = ∫⁻ y, F (z,a,y) ∂py z := by
  rw [← lintegral_map hF (measurable_pi_apply 1), forced_first, lintegral_map hF (by fun_prop)]

private lemma only_zero {X : Type*} [AddCommMonoid X] [TopologicalSpace X] (g : ℕ → X) :
    (∑' t : ℕ, if (t : ℕ∞) ≤ 0 then g t else 0) = g 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro b hb; simp [hb]

private lemma dsum_zero (g : ℕ → ℝ) : dsum 0 1 g = g 0 := by
  unfold dsum; rw [only_zero]; simp

private lemma ret_zero (R : Resp) (ω : ℕ → Obs) : retFrom 0 1 R 0 ω = R.at ω 0 := by
  simp only [retFrom, Nat.zero_add]
  rw [only_zero]; simp

private lemma mA : Measurable (fun o : Obs => bval o.2.1) := by
  unfold bval
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const measurable_const

private lemma qY (s : PHist 0) (z : EReal) (a : Bool) : Q spike 0 1 0 .Y 0 s z a = 0 := by
  unfold Q
  simp_rw [ret_zero]
  have hF : Measurable (fun o : Obs => o.2.2) := by fun_prop
  exact (first_F s z a hF).trans ((py_integral z (fun y => y)).trans (by ring))

private lemma qA (s : PHist 0) (z : EReal) (a : Bool) : Q spike 0 1 0 .A 0 s z a = bval a := by
  unfold Q
  simp_rw [ret_zero]
  exact (first_F s z a mA).trans (by simp)

private lemma mY (s : PHist 0) (z : EReal) (a : Bool) : m2 spike 0 1 0 .Y 0 s z a = 1 := by
  unfold m2
  simp_rw [ret_zero]
  have hm : Measurable (fun o : Obs => ENNReal.ofReal (o.2.2 ^ 2)) := by fun_prop
  exact (first_F' s z a hm).trans (py_second z)

private lemma mAct (s : PHist 0) (z : EReal) (a : Bool) :
    m2 spike 0 1 0 .A 0 s z a = ENNReal.ofReal (bval a ^ 2) := by
  unfold m2
  simp_rw [ret_zero]
  exact (first_F' s z a (mA.pow_const 2).ennreal_ofReal).trans (by simp)

private lemma cross0 (s : PHist 0) (z : EReal) (a : Bool) : crossMoment spike 0 1 0 0 s z a = 0 := by
  unfold crossMoment
  simp_rw [ret_zero]
  have hF : Measurable (fun o : Obs => o.2.2 * bval o.2.1) := (measurable_snd.comp measurable_snd).mul mA
  refine (first_F s z a hF).trans ?_
  rw [py_integral]; ring

private lemma globalY : (∫⁻ ω, ‖Yt ω 0‖ₑ ^ 2 ∂law spike 0) = 1 := by
  have hm : Measurable (fun o : Obs => ENNReal.ofReal (o.2.2 ^ 2)) := by fun_prop
  have h := first_int hm
  simp only [py_second, lintegral_const, measure_univ, mul_one] at h
  simp_rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact h

private def tent (x : ℝ) := max 0 (1 - |x|)

private lemma tent_ok : KernelOK tent := by
  refine ⟨by unfold tent; fun_prop, fun x => le_max_left _ _, ?_, 0, ⟨le_rfl, zero_le_one⟩, by norm_num [tent]⟩
  intro u hu
  exact max_eq_left (by linarith)

private lemma tent_one (j : ℕ) : kappa tent j = 1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2) := by
  have h : kappa tent j = ∫ x in (0:ℝ)..1, x^j - x^(j+1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    dsimp only [tent]
    rw [abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr hx.2), pow_succ]; ring
  rw [h, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
  simp; ring

private lemma tent_two (j : ℕ) :
    rho tent j = 1 / ((j:ℝ)+1) - 2 / ((j:ℝ)+2) + 1 / ((j:ℝ)+3) := by
  have h : rho tent j = ∫ x in (0:ℝ)..1, x^j - 2*x^(j+1) + x^(j+2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    dsimp only [tent]
    rw [abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr hx.2), pow_succ, pow_add]; ring
  have h1 : IntervalIntegrable (fun x : ℝ => x^j) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : IntervalIntegrable (fun x : ℝ => 2*x^(j+1)) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have h3 : IntervalIntegrable (fun x : ℝ => x^(j+2)) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp; ring

private lemma den_zero (t : ℕ) (s : PHist t) : den t s 0 = 1/2 := by norm_num [den, domain]

private lemma den_small (s : PHist 0) :
    Set.EqOn (den 0 s) (fun _ => (1:ℝ)/2) (Set.Icc (0-1/2) (0+1/2)) := by
  intro x hx
  exact if_pos (show x ∈ domain from ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private lemma const_diff {g : ℝ → ℝ} {v : ℝ}
    (hg : Set.EqOn g (fun _ => v) (Set.Icc (0-1/2) (0+1/2))) :
    TwiceDiffOn 0 (1/2) g ∧ ∀ x ∈ Set.Icc (0-1/2) (0+1/2), d2within 0 (1/2) g x = 0 := by
  let S : Set ℝ := Set.Icc (0-1/2) (0+1/2)
  have he : Set.EqOn (derivWithin g S) (0 : ℝ → ℝ) S := by
    intro x hx
    rw [derivWithin_congr hg (hg hx)]
    exact congrFun (derivWithin_const S v) x
  refine ⟨⟨(differentiableOn_const v).congr hg, (differentiableOn_const (0:ℝ)).congr he⟩, ?_⟩
  intro x hx
  change derivWithin (derivWithin g S) S x = 0
  rw [derivWithin_congr he (he hx), derivWithin_zero]; rfl

private lemma qdiff (s : PHist 0) (R : Resp) (a : Bool) :
    TwiceDiffOn 0 (1/2) (fun z : ℝ => Q spike 0 1 0 R 0 s z a) ∧
      ∀ x ∈ Set.Icc (0-1/2) (0+1/2), d2within 0 (1/2) (fun z : ℝ => Q spike 0 1 0 R 0 s z a) x = 0 := by
  cases R
  · exact const_diff (fun _ _ => qY _ _ _)
  · exact const_diff (fun _ _ => qA _ _ _)

private lemma a3 : Assumption3 spike 0 1 0 den := by
  refine ⟨score_density, ?_, ?_⟩
  · intro t ht
    have : t = 0 := by simpa using ht
    subst t
    refine ae_of_all _ fun ω => ?_
    exact (((const_diff (den_small (St ω 0))).1.1).continuousOn).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  · simp_rw [only_zero, den_zero]; norm_num

private lemma a4 : Assumption4 spike 0 1 0 den := by
  constructor
  · intro t ht
    have : t = 0 := by simpa using ht
    subst t
    refine ae_of_all _ fun ω R a => ?_
    cases R <;> simp only [qY, qA] <;> exact continuousAt_const
  · simp_rw [dsum_zero, dQ, qA, den_zero]; norm_num [bval]

private def env1 (t : ℕ) (_ : PHist t) : ℝ := 1

private lemma a56 : Assumptions56 spike 0 1 0 den tent := by
  refine ⟨1/2, env1, env1, ?_, ?_⟩
  · refine ⟨tent_ok, ?_, by norm_num, ?_, ?_, 1, ?_⟩
    · intro t ht
      have : t = 0 := by simpa using ht
      subst t
      refine ae_of_all _ fun ω R a => ?_
      cases R <;> simp only [mY, mAct] <;> exact continuousAt_const
    · intro t ht
      have : t = 0 := by simpa using ht
      subst t
      refine ⟨measurable_const, measurable_const, ae_of_all _ fun ω => ⟨le_rfl, ?_⟩⟩
      intro z _
      refine ⟨max_le ?_ le_rfl, fun a => ?_⟩
      · unfold den env1; split <;> norm_num
      · rw [mY]; simp [env1]
    · simp_rw [only_zero]; simp [env1]
    · intro t ht
      have : t = 0 := by simpa using ht
      subst t; rw [globalY, ENNReal.ofReal_one]
  · refine ⟨1/2, by norm_num, env1, env1, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have : t = 0 := by simpa using ht
      subst t
      refine ⟨measurable_const, measurable_const, fun s => ⟨(const_diff (den_small s)).1,
        fun R a => (qdiff s R a).1, ?_⟩⟩
      intro z hz
      refine ⟨?_, fun a => ?_⟩
      · rw [(const_diff (den_small s)).2 z hz]; norm_num [env1]
      · rw [(qdiff s .Y a).2 z hz, (qdiff s .A a).2 z hz]; norm_num [env1]
    · rw [only_zero]; simp [env1]
    · have hn (i j : ℕ) : ¬((i : ℕ∞) ≤ 0 ∧ (j : ℕ∞) ≤ 0 ∧ i < j) := by simp; omega
      simp only [if_neg (hn _ _), tsum_zero]; exact ENNReal.zero_lt_top
    · intro t ht
      have : t = 0 := by simpa using ht
      subst t
      exact ae_of_all _ fun ω a => by simp only [cross0]; exact continuousAt_const

private lemma ident_ratio : ratio9 spike 0 1 0 den = 0 := by
  simp only [ratio9, gradSum, dsum_zero, dQ, qY, sub_self, zero_mul, integral_zero, zero_div]

private lemma mean_y (a : Bool) : muRa spike 0 1 0 den .Y a 0 = 0 := by
  simp only [muRa, dsum_zero, qY, zero_mul, integral_zero, zero_div]

private lemma mean_a (a : Bool) : muRa spike 0 1 0 den .A a 0 = bval a := by
  simp only [muRa, dsum_zero, qA, Fdens, den_zero, integral_const, probReal_univ, one_smul]
  ring

private lemma yy (s : PHist 0) (a : Bool) : condCross spike 0 1 0 den .Y .Y 0 s a = 1 := by
  have ha : alphaR spike 0 1 0 den .Y 0 = 0 := by
    simp [alphaR, mta, qY, dmu, mean_y]
  have ht : tauR spike 0 1 0 den .Y = 0 := by simp [tauR, dmu, mean_y]
  simp only [condCross, ha, ht, mul_zero, sub_zero, ret_zero]
  have hF : Measurable (fun o : Obs => o.2.2 * o.2.2) := by fun_prop
  refine (first_F s 0 a hF).trans ?_
  rw [py_integral]; norm_num [amp]

private lemma positive_variance : 0 < VRD spike 0 1 0 den tent := by
  have hv : 0 < xi2 tent := by norm_num [xi2, tent_one, tent_two]
  have hy : 0 < VGH spike 0 1 0 den tent .Y .Y := by
    simp only [VGH, Fdens, one_pow, dsum_zero, den_zero, yy, Fintype.sum_bool, one_mul,
      integral_const, probReal_univ, one_smul]
    positivity
  rw [VRD, ident_ratio, dmu, mean_a, mean_a]
  simpa [bval] using hy

private def width (n : ℕ) : ℝ := if n = 0 then 1 else (Real.sqrt (n : ℝ))⁻¹

private lemma width_pos (n : ℕ) : 0 < width n := by
  unfold width
  split
  · exact zero_lt_one
  · rename_i h
    have : 0 < n := Nat.pos_of_ne_zero h
    positivity

private lemma width_rate : width =o[atTop] (fun n : ℕ => (n : ℝ)^(-(1:ℝ)/5)) := by
  rw [isLittleO_iff]
  intro c hc
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (gt_mem_nhds hc)] with n hn hh
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (width_pos n).le, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(-(1:ℝ)/5))]
  change (n:ℝ)^(-(3/10 : ℝ)) < c at hh
  apply le_trans _ (mul_le_mul_of_nonneg_right hh.le (by positivity))
  rw [← Real.rpow_add hn', show (-(3/10:ℝ)) + (-(1:ℝ)/5) = -(1/2:ℝ) by ring,
    Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow, width, if_neg hn.ne']

private lemma width_growth : Tendsto (fun n : ℕ => (n:ℝ)*width n) atTop atTop := by
  refine (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, width, if_neg hn.ne']
  rw [← div_eq_mul_inv, eq_div_iff (by positivity), ← sq, Real.sq_sqrt hn'.le]

private lemma width_bad : Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)*width n ^ 4)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*width n ^ 4) atTop (𝓝 0) := by
    refine (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [width, if_neg hn.ne', inv_pow, show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hn'.le]
    field_simp
  simpa using ENNReal.tendsto_ofReal h

private def badObs (h : ℝ) : Set Obs := {o | |o.1.toReal| ≤ h ∧ o.2.2 ≠ 0}

private lemma bad_meas (h : ℝ) : MeasurableSet (badObs h) :=
  (measurableSet_le (measurable_fst.ereal_toReal.abs) measurable_const).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const).compl

private lemma py_nonzero (z : EReal) : py z {x | x ≠ 0} ≤ ENNReal.ofReal (amp z ^ 2) := by
  have h : 0 ≤ amp z ^ 2 / 2 := by positivity
  have hp : amp z ≠ 0 := (amp_pos z).ne'
  simp only [py, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  simp [Set.indicator, hp, ← ENNReal.ofReal_add h h]

private lemma bad_probability (h : ℝ) :
    law spike 0 {ω | ω 1 ∈ badObs h} ≤ ENNReal.ofReal (h^4) := by
  let F := (badObs h).indicator (1 : Obs → ℝ≥0∞)
  have hF : Measurable F := measurable_const.indicator (bad_meas h)
  have he : law spike 0 {ω | ω 1 ∈ badObs h} = ∫⁻ ω, F (ω 1) ∂law spike 0 := by
    have e : (fun ω : ℕ → Obs => F (ω 1)) = {ω : ℕ → Obs | ω 1 ∈ badObs h}.indicator 1 := by
      funext ω; by_cases hx : ω 1 ∈ badObs h <;> simp [F, Set.indicator, hx]
    rw [e]
    exact (lintegral_indicator_one ((bad_meas h).preimage
      (show Measurable (fun ω : ℕ → Obs => ω 1) from measurable_pi_apply _))).symm
  rw [he, first_int hF]
  apply le_trans (b := ∫⁻ _ : EReal, ENNReal.ofReal (h^4) ∂score)
  · apply lintegral_mono_ae
    filter_upwards [score_nz] with z hz
    by_cases hx : |z.toReal| ≤ h
    · have e : (fun y => F (z,thr 0 z,y)) = {y : ℝ | y ≠ 0}.indicator 1 := by
        funext y; simp [F, badObs, Set.indicator, hx]
      change (∫⁻ y, F (z,thr 0 z,y) ∂py z) ≤ ENNReal.ofReal (h^4)
      rw [e]
      refine (lintegral_indicator_one (μ := py z) (measurableSet_singleton (0:ℝ)).compl).trans_le ?_
      refine (py_nonzero z).trans (ENNReal.ofReal_le_ofReal ?_)
      have h0 : amp z ≤ h^2 := by
        rw [amp, if_neg hz]
        exact (min_le_right _ _).trans (sq_le_sq.mpr (hx.trans (le_abs_self _)))
      rw [show (4:ℕ) = 2*2 by decide, pow_mul]
      exact pow_le_pow_left₀ (amp_pos z).le h0 _
    · simp [F, badObs, hx]
  · simp

private def bad (n : ℕ) : Set (Sample n) :=
  ⋃ i : Fin n, {D | (D i) 1 ∈ badObs (width n)}

private lemma rare_bad : Tendsto (fun n => sampleLaw spike 0 n (bad n)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' width_bad (Eventually.of_forall fun n => bot_le) ?_
  refine Eventually.of_forall fun n => ?_
  unfold bad
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (width n ^ 4) := by
      apply sum_le_sum
      intro i _
      have hm : MeasurableSet {ω : ℕ → Obs | ω 1 ∈ badObs (width n)} :=
        (bad_meas _).preimage (show Measurable (fun ω : ℕ → Obs => ω 1) from measurable_pi_apply _)
      exact ((measurePreserving_eval (fun _ : Fin n => law spike 0) i).measure_preimage
        hm.nullMeasurableSet).trans_le (bad_probability _)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]; simp

private lemma kernel_vanish {n : ℕ} {D : Sample n} (hD : D ∉ bad n) (i : Fin n) :
    kw tent (width n) 0 (Zt (D i) 0) = 0 ∨ Yt (D i) 0 = 0 := by
  by_cases hy : Yt (D i) 0 = 0
  · exact Or.inr hy
  left
  have hz : width n < |(Zt (D i) 0).toReal| := by
    by_contra! h
    exact hD (Set.mem_iUnion.mpr ⟨i, h, hy⟩)
  unfold kw
  split
  · exact rfl
  · apply tent_ok.2.2.1
    rw [sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (width_pos _).le)]
    exact (lt_div_iff₀ (width_pos n)).mpr (by simpa using hz)

private lemma fitted_zero {n : ℕ} {D : Sample n} (hD : D ∉ bad n) :
    llrFit 1 0 tent (width n) 0 .Y D = 0 := by
  let obj := llrObj 1 0 tent (width n) 0 .Y D
  have hnonneg (θ : LLRParam 0) : 0 ≤ obj θ := by
    unfold obj llrObj
    apply mul_nonneg (by positivity)
    refine sum_nonneg fun i _ => sum_nonneg fun t _ => mul_nonneg ?_ (sq_nonneg _)
    rw [one_pow, one_mul]
    unfold kw; split <;> [exact le_rfl; exact tent_ok.2.1 _]
  have hz : obj 0 = 0 := by
    unfold obj llrObj
    refine mul_eq_zero_of_right _ ?_
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro t _
    rw [show t = 0 from Fin.ext (by simp)]
    rcases kernel_vanish hD i with hk | hy
    · simp [hk]
    · simp [llrResid, Gam, Resp.at, hy]
  have hmin : (0 : LLRParam 0) ∈ minNormArgmin obj := by
    constructor
    · intro θ; rw [hz]; exact hnonneg _
    · intro θ _
      simp [sqNorm]; positivity
  have he : (minNormArgmin obj).Nonempty := ⟨0,hmin⟩
  have hs : llrFit 1 0 tent (width n) 0 .Y D ∈ minNormArgmin obj := by
    change selParam (minNormArgmin obj) ∈ minNormArgmin obj
    rw [selParam, dif_pos he]
    exact he.some_mem
  have hi := hs.2 0 hmin.1
  generalize llrFit 1 0 tent (width n) 0 .Y D = θ at hi ⊢
  simp [sqNorm] at hi
  rcases θ with ⟨u,v,w,x⟩
  have hu : u = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg w, sq_nonneg x]
  have hv : v = 0 := by
    funext i
    rw [show i = 0 from Fin.ext (by simp)]
    change v 0 = 0
    nlinarith [sq_nonneg u, sq_nonneg w, sq_nonneg x]
  have hw : w = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v 0), sq_nonneg x]
  have hx : x = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v 0), sq_nonneg w]
  rw [hu,hv,hw,hx]; rfl

private lemma on_good {n : ℕ} {D : Sample n} (hD : D ∉ bad n) :
    tauHatRD 1 0 tent (width n) 0 D = 0 ∧ VhatRD 1 0 tent (width n) 0 D = 0 := by
  have ht : tauHatRD 1 0 tent (width n) 0 D = 0 := by
    simp [tauHatRD, tauHat, fitted_zero hD]
  have hp (i : Fin n) : psiHat 1 0 tent (width n) 0 .Y D i = 0 := by
    have he (k : Fin 3) : (∑ t : Fin (0+1), (1:ℝ)^(t:ℕ) * kw tent (width n) 0 (Zt (D i) t) *
        rvec 0 tent (width n) D i t k * residHat 1 0 tent (width n) 0 .Y D i t) = 0 := by
      apply sum_eq_zero
      intro t _
      rw [show t = 0 from Fin.ext (by simp)]
      rcases kernel_vanish hD i with hk | hy
      · simp [hk]
      · simp [residHat, fitted_zero hD, llrResid, Gam, Resp.at, hy]
    unfold psiHat
    simp_rw [he]
    simp [Matrix.mulVec, dotProduct]
  exact ⟨ht, by simp [VhatRD, ht, Vhat, hp]⟩

private lemma high_probability (E : ∀ n, Set (Sample n)) (hg : ∀ n D, D ∉ bad n → D ∈ E n)
    {p : ℝ≥0∞} (ht : Tendsto (fun n => sampleLaw spike 0 n (E n)) atTop (𝓝 p)) : 1 ≤ p := by
  have h := ht.add rare_bad
  rw [add_zero] at h
  apply ge_of_tendsto h
  refine Eventually.of_forall fun n => ?_
  have hsub : Set.univ ⊆ E n ∪ bad n := by
    intro D _
    exact or_iff_not_imp_right.mpr (hg n D)
  have hh := (measure_mono (μ := sampleLaw spike 0 n) hsub).trans (measure_union_le _ _)
  rw [measure_univ] at hh
  exact hh

private lemma discount : DiscountOK 0 1 := ⟨zero_lt_one, le_rfl, fun h => by simp at h⟩
private lemma observed : ObservedHorizon 0 (fun _ => 0) := by
  constructor
  · intro k hk _; exact_mod_cast hk
  · intro h; simp at h

open Set in
theorem solution : ¬ (∀ (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hγ : DiscountOK T γ) (hA3 : Assumption3 M T γ c f) (hA4 : Assumption4 M T γ c f)
    (hA56 : Assumptions56 M T γ c f K) (hTn : ObservedHorizon T Tn) (hpos : ∀ n, 0 < h n)
    (ho : h =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hV : 0 < VRD M T γ c f K)
    (hInf : T = ⊤ → ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
      (3 + ε) * Real.log (h n)⁻¹ / Real.log γ⁻¹ ≤ (Tn n : ℝ))
    (α : ℝ) (hα : 0 < α ∧ α < 1),
      Tendsto (fun n => sampleLaw M c n {D : Sample n |
        ratio9 M T γ c f ∈ Icc
          (tauHatRD γ c K (h n) (Tn n) D - stdNormalQuantile (1 - α / 2) *
            Real.sqrt (VhatRD γ c K (h n) (Tn n) D) / Real.sqrt ((n : ℝ) * h n))
          (tauHatRD γ c K (h n) (Tn n) D + stdNormalQuantile (1 - α / 2) *
            Real.sqrt (VhatRD γ c K (h n) (Tn n) D) / Real.sqrt ((n : ℝ) * h n))})
      atTop (𝓝 (ENNReal.ofReal (1 - α))) ) := by
  intro h
  have hh := h spike 0 1 0 den tent width (fun _ => 0) discount a3 a4 a56 observed width_pos
    width_rate width_growth positive_variance (by intro h; simp at h) (1/2) (by norm_num)
  apply (show ¬ (1:ℝ≥0∞) ≤ ENNReal.ofReal (1 - 1/2) by norm_num)
  refine high_probability _ ?_ hh
  intro n D hD
  simp [ident_ratio, (on_good hD).1, (on_good hD).2]
