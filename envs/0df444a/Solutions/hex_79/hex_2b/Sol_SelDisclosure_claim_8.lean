-- Prove2me | solution 1 for SelDisclosure.claim_8
-- status  : ACCEPTED   (disprove)
-- author  : @amenyxia
-- created : 2026-12-18T07:10:01.217368+00:00
-- url     : https://prove2.me/submissions/2ab71a0f-7fa7-42c2-88a3-9bbca067f978

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_2c.hex_eb.Def_SelDisclosure_FOSDLeStates

open MeasureTheory ProbabilityTheory Filter Topology
open SelDisclosure

section Counterexample

private noncomputable def gfun (x : ℝ) : ℝ := max 0 (6 * x * (1 - x))

private lemma gfun_nonneg (x : ℝ) : 0 ≤ gfun x := le_max_left _ _

private lemma gfun_support (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) : gfun x = 0 := by
  unfold gfun
  apply max_eq_left
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h <;> nlinarith

private lemma gfun_of_mem (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : gfun x = 6 * x * (1 - x) := by
  unfold gfun
  apply max_eq_right
  nlinarith [hx.1, hx.2]

private lemma gfun_eq_indicator : gfun = Set.indicator (Set.Icc 0 1) (fun x => 6 * x * (1 - x)) := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, gfun_of_mem x hx]
  · rw [Set.indicator_of_notMem hx, gfun_support x hx]

private lemma gfun_cont : Continuous gfun := continuous_const.max (by fun_prop)

private lemma gfun_integrable : Integrable gfun := by
  rw [gfun_eq_indicator]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

private lemma gfun_total : ∫ x, gfun x = 1 := by
  rw [gfun_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hfn : (fun x : ℝ => 6 * x * (1 - x)) = fun x => 6 * x - 6 * x ^ 2 := by funext x; ring
  rw [hfn, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp [integral_pow]; norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x ^ 2).intervalIntegrable _ _

private noncomputable def pfun (x : ℝ) : ℝ := 6 * x * (1 - x)

private lemma pfun_contDiff : ContDiff ℝ ⊤ pfun := by unfold pfun; fun_prop

private lemma leftDerivIter_gfun (n : ℕ) :
    ∀ y ∈ Set.Ioc (0 : ℝ) 1, leftDerivIter gfun n y = iteratedDeriv n pfun y := by
  induction n with
  | zero =>
    intro y hy
    simp only [leftDerivIter, iteratedDeriv_zero]
    exact gfun_of_mem y (Set.Ioc_subset_Icc_self hy)
  | succ n ih =>
    intro y hy
    simp only [leftDerivIter]
    have hev : leftDerivIter gfun n =ᶠ[nhdsWithin y (Set.Iic y)] iteratedDeriv n pfun := by
      have : Set.Ioc 0 y ∈ nhdsWithin y (Set.Iic y) := Ioc_mem_nhdsLE hy.1
      filter_upwards [this] with z hz
      exact ih z ⟨hz.1, hz.2.trans hy.2⟩
    rw [hev.derivWithin_eq (ih y hy)]
    have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) y :=
      (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) y
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic y), iteratedDeriv_succ]

private lemma gfun_mainText : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter gfun n) (Set.Iic x) x := by
  intro n x hx
  have hev : leftDerivIter gfun n =ᶠ[nhdsWithin x (Set.Iic x)] iteratedDeriv n pfun := by
    have : Set.Ioc 0 x ∈ nhdsWithin x (Set.Iic x) := Ioc_mem_nhdsLE hx.1
    filter_upwards [this] with z hz
    exact leftDerivIter_gfun n z ⟨hz.1, hz.2.trans hx.2⟩
  have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) x :=
    (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) x
  exact hd.differentiableWithinAt.congr_of_eventuallyEq hev (leftDerivIter_gfun n x hx)

private noncomputable def G0 : Game 2 (Fin 2) where
  θ := ![0, 1]
  θ_mono := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  prior := ![1, 0]
  prior_nonneg := by intro j; fin_cases j <;> simp
  prior_sum := by simp
  f := fun j d => if d = j then 1 else 0
  f_nonneg := by intro j d; split_ifs <;> norm_num
  f_sum := by intro j; simp
  g := fun _ => gfun
  g_nonneg := fun _ x => gfun_nonneg x
  g_support := fun _ x hx => gfun_support x hx
  g_integrable := fun _ => gfun_integrable
  g_total := fun _ => gfun_total

private lemma G0_mainText : MainTextData G0 :=
  ⟨gfun, fun _ => rfl, gfun_cont.continuousOn, by simp [gfun], gfun_mainText⟩

private lemma dataset_G0_apply (t : ℝ × Fin 2) (d : Fin 2) :
    dataset G0 t d = if d = t.2 then t.1 else 0 := by
  simp [dataset, G0]

private lemma measurable_dataset_G0 : Measurable (dataset G0) := by
  refine measurable_pi_lambda _ fun d => ?_
  have h1 : Measurable fun t : ℝ × Fin 2 => t.1 := measurable_fst
  have h2 : Measurable fun t : ℝ × Fin 2 => G0.f t.2 d :=
    (measurable_of_countable (fun j : Fin 2 => G0.f j d)).comp measurable_snd
  exact h1.mul h2

private noncomputable def σ0 : Kernel (ℝ × Fin 2) (Fin 2 → ℝ) :=
  Kernel.deterministic (dataset G0) measurable_dataset_G0

private lemma isMarkov_σ0 : IsMarkovKernel σ0 := by
  unfold σ0; infer_instance

private noncomputable def e0 : Fin 2 → ℝ := ![1, 0]
private noncomputable def e1 : Fin 2 → ℝ := ![0, 1]

private lemma e0_belief : IsBeliefVec e0 := by
  refine ⟨fun j => by fin_cases j <;> norm_num [e0], by simp [e0]⟩

private lemma e1_belief : IsBeliefVec e1 := by
  refine ⟨fun j => by fin_cases j <;> norm_num [e1], by simp [e1]⟩

private lemma postMean_G0 (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (m : Fin 2 → ℝ) :
    postMean G0 β m = β m 1 := by
  simp [postMean, G0, Fin.sum_univ_two]

private noncomputable def βP (m : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if m 0 = 0 ∧ 0 < m 1 then e1 else e0

private noncomputable def βQ (_ : Fin 2 → ℝ) : Fin 2 → ℝ := e0

private lemma measurable_βP : ∀ j, Measurable fun m => βP m j := by
  intro j
  have hset : MeasurableSet {m : Fin 2 → ℝ | m 0 = 0 ∧ 0 < m 1} :=
    (measurableSet_eq.preimage (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  have : (fun m => βP m j) = fun m => if m 0 = 0 ∧ 0 < m 1 then e1 j else e0 j := by
    ext m; unfold βP; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite hset measurable_const measurable_const

private lemma typeLaw_G0_eq :
    typeLaw G0 = (volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))).map
      (fun μ : ℝ => (μ, (0 : Fin 2))) := by
  simp [typeLaw, G0, Fin.sum_univ_two]

private lemma typeLaw_G0_isFinite : IsFiniteMeasure (typeLaw G0) := by
  rw [typeLaw_G0_eq]
  have : IsFiniteMeasure (volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hg : ∫⁻ a, ENNReal.ofReal (gfun a) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal gfun_integrable
        (ae_of_all _ gfun_nonneg), gfun_total, ENNReal.ofReal_one]
    rw [hg]; exact ENNReal.one_lt_top
  infer_instance

private lemma measurable_pair_ds : Measurable (fun t : ℝ × Fin 2 => (t, dataset G0 t)) :=
  measurable_id.prodMk measurable_dataset_G0

private lemma jointLaw_G0_eq :
    jointLaw G0 σ0 = (typeLaw G0).map (fun t => (t, dataset G0 t)) := by
  have hfin := typeLaw_G0_isFinite
  have hmk := isMarkov_σ0
  ext S hS
  rw [jointLaw, Measure.compProd_apply hS, Measure.map_apply measurable_pair_ds hS]
  have hcongr : (fun a => σ0 a (Prod.mk a ⁻¹' S)) =
      fun a => Set.indicator ((fun t => (t, dataset G0 t)) ⁻¹' S) (fun _ => 1) a := by
    ext a
    have hm : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
    rw [σ0, Kernel.deterministic_apply, Measure.dirac_apply' (dataset G0 a) hm]
    classical
    rw [Set.indicator_apply]
    by_cases h : (a, dataset G0 a) ∈ S <;> simp [h]
  rw [hcongr, lintegral_indicator (hS.preimage measurable_pair_ds)]
  simp

private lemma msgLaw_G0_map :
    msgLaw G0 σ0 = (typeLaw G0).map (dataset G0) := by
  rw [msgLaw, jointLaw_G0_eq, Measure.map_map measurable_snd measurable_pair_ds]
  rfl

private lemma canSend_self_G0 (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    CanSend (dataset G0 t) (dataset G0 t) := by
  refine ⟨fun d => ?_, le_rfl⟩
  change 0 ≤ dataset G0 t d
  rw [dataset_G0_apply]
  split_ifs <;> linarith [ht.1]

private lemma outcomeAt_eq_of (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (t : ℝ × Fin 2)
    (ht : t.1 ∈ Set.Icc (0 : ℝ) 1)
    (hopt : ∀ m', CanSend (dataset G0 t) m' → postMean G0 β m' ≤ postMean G0 β (dataset G0 t)) :
    outcomeAt G0 β (dataset G0 t) = postMean G0 β (dataset G0 t) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, dataset G0 t, canSend_self_G0 t ht, rfl⟩
    · rintro _ ⟨m', hm', rfl⟩
      exact hopt m' hm'
  · apply le_csSup
    · refine ⟨postMean G0 β (dataset G0 t), ?_⟩
      rintro _ ⟨m', hm', rfl⟩
      exact hopt m' hm'
    · exact ⟨dataset G0 t, canSend_self_G0 t ht, rfl⟩

private lemma imitEq_of (β : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hbel : ∀ m, IsBeliefVec (β m))
    (hmeas : ∀ j, Measurable fun m => β m j)
    (hβ0 : ∀ μ, β (dataset G0 (μ, 0)) = e0)
    (hopt : ∀ t : ℝ × Fin 2, t.1 ∈ Set.Icc (0 : ℝ) 1 →
      ∀ m', CanSend (dataset G0 t) m' → postMean G0 β m' ≤ postMean G0 β (dataset G0 t))
    (hninc : ∀ t : ℝ × Fin 2, t.1 ∈ Set.Icc (0 : ℝ) 1 →
      ¬ G0.θ t.2 < outcomeAt G0 β (dataset G0 t)) :
    IsImitationEq G0 σ0 β := by
  refine ⟨⟨isMarkov_σ0, hbel, ⟨hmeas, ?_⟩, ?_⟩, ?_⟩
  · intro j A hA
    have hset_meas : MeasurableSet {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
      ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter
        (hA.preimage measurable_snd)
    have hofReal : Measurable fun m => ENNReal.ofReal (β m j) :=
      ENNReal.measurable_ofReal.comp (hmeas j)
    rw [jointLaw_G0_eq, Measure.map_apply measurable_pair_ds hset_meas,
      msgLaw_G0_map, setLIntegral_map hA hofReal measurable_dataset_G0,
      typeLaw_G0_eq]
    have hm0 : Measurable (fun μ : ℝ => (μ, (0 : Fin 2))) := measurable_id.prodMk measurable_const
    have hpre_meas1 : MeasurableSet ((fun t : ℝ × Fin 2 => (t, dataset G0 t)) ⁻¹'
        {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A}) :=
      hset_meas.preimage measurable_pair_ds
    have hcomp_meas : Measurable fun x => ENNReal.ofReal (β (dataset G0 x) j) :=
      hofReal.comp measurable_dataset_G0
    rw [Measure.map_apply hm0 hpre_meas1,
      setLIntegral_map (hA.preimage measurable_dataset_G0) hcomp_meas hm0]
    rcases j with ⟨_ | _ | n, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      rw [hj0]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G0 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 0 ∧ p.2 ∈ A}) =
          (fun μ : ℝ => dataset G0 (μ, 0)) ⁻¹' A := by
        ext μ; simp
      rw [hpre_eq]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (β (dataset G0 (x, 0)) 0)) (fun _ => 1)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G0 ⁻¹' A)) := by
        intro μ _
        dsimp only
        rw [hβ0 μ]
        simp [e0]
      rw [setLIntegral_congr_fun ((hA.preimage measurable_dataset_G0).preimage hm0) hset]
      simp; rfl
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [hj1]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G0 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 1 ∧ p.2 ∈ A}) = ∅ := by
        ext μ; simp
      rw [hpre_eq, measure_empty]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (β (dataset G0 (x, 0)) 1)) (fun _ => 0)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G0 ⁻¹' A)) := by
        intro μ _
        dsimp only
        rw [hβ0 μ]
        simp [e0]
      rw [setLIntegral_congr_fun ((hA.preimage measurable_dataset_G0).preimage hm0) hset]
      simp
    · omega
  · intro t ht
    rw [σ0, Kernel.deterministic_apply]
    refine measure_mono_null (t := {dataset G0 t}ᶜ) (fun m hm heq => ?_) ?_
    · rw [Set.mem_singleton_iff] at heq
      subst heq
      exact hm ⟨canSend_self_G0 t ht, hopt t ht⟩
    · rw [Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton _))]
      simp
  · intro t ht
    refine ⟨?_, fun h => absurd h (hninc t ht), fun _ => Kernel.deterministic_apply measurable_dataset_G0 t⟩
    rw [σ0, Kernel.deterministic_apply]
    refine measure_mono_null (t := {dataset G0 t}ᶜ) (fun m hm heq => ?_) ?_
    · rw [Set.mem_singleton_iff] at heq
      subst heq
      exact hm ⟨t.1, ht, t.2, rfl⟩
    · rw [Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton _))]
      simp

private lemma postMean_βP (m : Fin 2 → ℝ) :
    postMean G0 βP m = if m 0 = 0 ∧ 0 < m 1 then 1 else 0 := by
  rw [postMean_G0]; unfold βP; split_ifs <;> simp [e0, e1]

private lemma imitEq_P : IsImitationEq G0 σ0 βP := by
  apply imitEq_of βP
  · intro m; unfold βP; split_ifs; exact e1_belief; exact e0_belief
  · exact measurable_βP
  · intro μ; unfold βP; rw [if_neg]; simp [dataset_G0_apply]
  · rintro ⟨μ, ⟨_ | _ | n, hj⟩⟩ ht m' hm'
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      rw [hj0] at hm' ⊢
      have h1 : m' 1 = 0 := by
        have a := hm'.1 1
        have b := hm'.2 1
        simp only [Pi.zero_apply] at a
        change m' 1 ≤ dataset G0 (μ, 0) 1 at b
        rw [dataset_G0_apply] at b
        norm_num at b
        linarith
      rw [postMean_βP m', if_neg (by simp [h1]), postMean_βP, if_neg]
      simp [dataset_G0_apply]
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [hj1] at hm' ⊢
      by_cases hμ : 0 < μ
      · have hpm : postMean G0 βP (dataset G0 (μ, 1)) = 1 := by
          rw [postMean_βP, if_pos]
          simp [dataset_G0_apply, hμ]
        rw [hpm, postMean_βP]; split_ifs <;> norm_num
      · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ) ht.1
        have hm'eq : m' = dataset G0 (μ, 1) := by
          funext d
          have a := hm'.1 d
          have b := hm'.2 d
          simp only [Pi.zero_apply] at a
          change m' d ≤ dataset G0 (μ, 1) d at b
          rw [dataset_G0_apply] at b ⊢
          simp only [hμ0] at b ⊢
          split_ifs at b ⊢ <;> linarith
        rw [hm'eq]
    · omega
  · rintro ⟨μ, ⟨_ | _ | n, hj⟩⟩ ht
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      rw [hj0] at ht ⊢
      rw [outcomeAt_eq_of βP ⟨μ, 0⟩ ht (fun m' hm' => ?_)]
      · rw [postMean_βP, if_neg]; simp [G0]; simp [dataset_G0_apply]
      · have h1 : m' 1 = 0 := by
          have a := hm'.1 1; have b := hm'.2 1
          simp only [Pi.zero_apply] at a
          change m' 1 ≤ dataset G0 (μ, 0) 1 at b
          rw [dataset_G0_apply] at b; norm_num at b; linarith
        rw [postMean_βP m', if_neg (by simp [h1]), postMean_βP, if_neg]
        simp [dataset_G0_apply]
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [hj1] at ht ⊢
      rw [outcomeAt_eq_of βP ⟨μ, 1⟩ ht (fun m' hm' => ?_)]
      · rw [postMean_βP]; split_ifs <;> simp [G0]
      · by_cases hμ : 0 < μ
        · have h01 : dataset G0 (μ, 1) 0 = 0 ∧ 0 < dataset G0 (μ, 1) 1 := by
            simp [dataset_G0_apply, hμ]
          simp only [postMean_βP, if_pos h01]
          split_ifs <;> norm_num
        · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ) ht.1
          have hm'eq : m' = dataset G0 (μ, 1) := by
            funext d
            have a := hm'.1 d; have b := hm'.2 d; simp only [Pi.zero_apply] at a
            change m' d ≤ dataset G0 (μ, 1) d at b
            rw [dataset_G0_apply] at b ⊢; simp only [hμ0] at b ⊢
            split_ifs at b ⊢ <;> linarith
          rw [hm'eq]
    · omega

private lemma imitEq_Q : IsImitationEq G0 σ0 βQ := by
  apply imitEq_of βQ
  · intro _; exact e0_belief
  · intro _; exact measurable_const
  · intro _; rfl
  · intro t _ m' _; simp [postMean_G0, βQ]
  · intro t ht
    rw [outcomeAt_eq_of βQ t ht (fun m' _ => by simp [postMean_G0, βQ])]
    rw [postMean_G0, βQ]
    rcases t.2 with ⟨_ | _ | n, hj⟩
    · simp [e0, G0]
    · simp [e0, G0]
    · omega

end Counterexample

theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G G' : Game J D) (hG : MainTextData G)
    (hG' : MainTextData G') (hθ : G'.θ = G.θ) (hf : G'.f = G.f)
    (hprior : FOSDLeStates G.θ G.prior G'.prior)
    (hmass : ∀ j, FOSDLeDensity (G'.g j) (G.g j))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β'),
    ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β j μ ≤ uhat G' β' j μ) := by
  intro H
  have h := H G0 G0 G0_mainText G0_mainText rfl rfl (fun _ => le_rfl) (fun _ _ => le_rfl)
    σ0 βP imitEq_P σ0 βQ imitEq_Q 1 (1/2) (by norm_num)
  have h01 : dataset G0 (1 / 2, (1 : Fin 2)) 0 = 0 ∧ 0 < dataset G0 (1 / 2, (1 : Fin 2)) 1 := by
    simp [dataset_G0_apply]
  have hp : uhat G0 βP 1 (1/2) = 1 := by
    unfold uhat
    rw [outcomeAt_eq_of βP (1/2, 1) (by norm_num) (fun m' _ => by
      simp only [postMean_βP, if_pos h01]
      split_ifs <;> norm_num)]
    rw [postMean_βP, if_pos h01]
  have hq : uhat G0 βQ 1 (1/2) = 0 := by
    unfold uhat
    rw [outcomeAt_eq_of βQ (1/2, 1) (by norm_num) (fun m' _ => by simp [postMean_G0, βQ])]
    simp [postMean_G0, βQ, e0]
  rw [hp, hq] at h
  norm_num at h
