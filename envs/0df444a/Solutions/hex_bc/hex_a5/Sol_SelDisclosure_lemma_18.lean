-- Prove2me | solution 1 for SelDisclosure.lemma_18
-- status  : ACCEPTED   (disprove)
-- author  : @amenyxia
-- created : 2026-12-18T07:39:36.84148+00:00
-- url     : https://prove2.me/submissions/8d6ddc77-de8d-4966-aa15-c16c4c923f7b

import Mathlib
import Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue

open MeasureTheory ProbabilityTheory Filter
open SelDisclosure

section Counterexample18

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

private noncomputable def G18 : Game 2 (Fin 2) where
  θ := ![0, 1]
  θ_mono := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  prior := ![3 / 4, 1 / 4]
  prior_nonneg := by intro j; fin_cases j <;> norm_num
  prior_sum := by simp [Fin.sum_univ_two]; norm_num
  f := fun j d => if d = j then 1 else 0
  f_nonneg := by intro j d; split_ifs <;> norm_num
  f_sum := by intro j; simp
  g := fun _ => gfun
  g_nonneg := fun _ x => gfun_nonneg x
  g_support := fun _ x hx => gfun_support x hx
  g_integrable := fun _ => gfun_integrable
  g_total := fun _ => gfun_total

private lemma G18_general : GeneralData G18 := fun _ => gfun_cont

private lemma dataset_G18_apply (t : ℝ × Fin 2) (d : Fin 2) :
    dataset G18 t d = if d = t.2 then t.1 else 0 := by
  simp [dataset, G18]

private lemma measurable_dataset_G18 : Measurable (dataset G18) := by
  refine measurable_pi_lambda _ fun d => ?_
  have h1 : Measurable fun t : ℝ × Fin 2 => t.1 := measurable_fst
  have h2 : Measurable fun t : ℝ × Fin 2 => G18.f t.2 d :=
    (measurable_of_countable (fun j : Fin 2 => G18.f j d)).comp measurable_snd
  exact h1.mul h2

private noncomputable def σ18 : Kernel (ℝ × Fin 2) (Fin 2 → ℝ) :=
  Kernel.deterministic (dataset G18) measurable_dataset_G18

private lemma isMarkov_σ18 : IsMarkovKernel σ18 := by
  unfold σ18; infer_instance

private noncomputable def e0 : Fin 2 → ℝ := ![1, 0]
private noncomputable def e1 : Fin 2 → ℝ := ![0, 1]

private lemma e0_belief : IsBeliefVec e0 := by
  refine ⟨fun j => by fin_cases j <;> norm_num [e0], by simp [e0]⟩

private lemma e1_belief : IsBeliefVec e1 := by
  refine ⟨fun j => by fin_cases j <;> norm_num [e1], by simp [e1]⟩

private noncomputable def β18 (m : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if m 0 = 0 ∧ 0 < m 1 then e1 else e0

private lemma measurable_β18 : ∀ j, Measurable fun m => β18 m j := by
  intro j
  have hset : MeasurableSet {m : Fin 2 → ℝ | m 0 = 0 ∧ 0 < m 1} :=
    (measurableSet_eq.preimage (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  have : (fun m => β18 m j) = fun m => if m 0 = 0 ∧ 0 < m 1 then e1 j else e0 j := by
    ext m; unfold β18; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite hset measurable_const measurable_const

private lemma postMean_G18 (m : Fin 2 → ℝ) : postMean G18 β18 m = β18 m 1 := by
  simp [postMean, G18, Fin.sum_univ_two]

private noncomputable def νg : Measure ℝ := volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))

private lemma νg_univ : νg Set.univ = 1 := by
  rw [νg, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal gfun_integrable (ae_of_all _ gfun_nonneg),
    gfun_total, ENNReal.ofReal_one]

private lemma νg_isFinite : IsFiniteMeasure νg := by
  constructor; rw [νg_univ]; exact ENNReal.one_lt_top

private lemma νg_ae_Ioc : ∀ᵐ μ ∂νg, μ ∈ Set.Ioc (0 : ℝ) 1 := by
  have hc : MeasurableSet {a : ℝ | a ∉ Set.Ioc (0 : ℝ) 1} := measurableSet_Ioc.compl
  rw [ae_iff, νg, withDensity_apply _ hc]
  have hzero_pt : Measure.restrict volume ({0} : Set ℝ) = 0 :=
    Measure.restrict_eq_zero.mpr Real.volume_singleton
  have hsub : {a : ℝ | a ∉ Set.Ioc (0 : ℝ) 1} = ({0} : Set ℝ) ∪ {a : ℝ | a ∉ Set.Icc (0 : ℝ) 1} := by
    ext a
    simp only [Set.mem_Ioc, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, not_and_or, not_le, not_lt]
    constructor
    · rintro (h | h)
      · rcases eq_or_lt_of_le h with rfl | hlt
        · left; rfl
        · right; left; exact hlt
      · right; right; exact h
    · rintro (rfl | h | h)
      · left; exact le_rfl
      · left; exact h.le
      · right; exact h
  rw [hsub]
  have h1 : ∫⁻ a in ({0} : Set ℝ), ENNReal.ofReal (gfun a) = 0 := by
    rw [hzero_pt, lintegral_zero_measure]
  have h2 : ∫⁻ a in {a : ℝ | a ∉ Set.Icc (0 : ℝ) 1}, ENNReal.ofReal (gfun a) = 0 := by
    have hcompl : MeasurableSet {a : ℝ | a ∉ Set.Icc (0 : ℝ) 1} := measurableSet_Icc.compl
    have hcongr : Set.EqOn (fun a => ENNReal.ofReal (gfun a)) (fun _ => 0) {a | a ∉ Set.Icc (0 : ℝ) 1} := by
      intro a ha; dsimp only; rw [gfun_support a ha, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hcompl hcongr]
    simp
  have hle := lintegral_union_le (μ := (volume : Measure ℝ))
    (fun a => ENNReal.ofReal (gfun a)) {0} {a | a ∉ Set.Icc (0 : ℝ) 1}
  rw [h1, h2, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma typeLaw_G18_eq :
    typeLaw G18 =
      ENNReal.ofReal (3 / 4) • νg.map (fun μ : ℝ => (μ, (0 : Fin 2))) +
      ENNReal.ofReal (1 / 4) • νg.map (fun μ : ℝ => (μ, (1 : Fin 2))) := by
  simp [typeLaw, G18, νg, Fin.sum_univ_two]

private lemma typeLaw_G18_isFinite : IsFiniteMeasure (typeLaw G18) := by
  have := νg_isFinite
  constructor
  rw [typeLaw_G18_eq, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private lemma measurable_pair_ds : Measurable (fun t : ℝ × Fin 2 => (t, dataset G18 t)) :=
  measurable_id.prodMk measurable_dataset_G18

private lemma jointLaw_G18_eq :
    jointLaw G18 σ18 = (typeLaw G18).map (fun t => (t, dataset G18 t)) := by
  have hfin := typeLaw_G18_isFinite
  have hmk := isMarkov_σ18
  ext S hS
  rw [jointLaw, Measure.compProd_apply hS, Measure.map_apply measurable_pair_ds hS]
  have hcongr : (fun a => σ18 a (Prod.mk a ⁻¹' S)) =
      fun a => Set.indicator ((fun t => (t, dataset G18 t)) ⁻¹' S) (fun _ => 1) a := by
    ext a
    have hm : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
    rw [σ18, Kernel.deterministic_apply, Measure.dirac_apply' (dataset G18 a) hm]
    classical
    rw [Set.indicator_apply]
    by_cases h : (a, dataset G18 a) ∈ S <;> simp [h]
  rw [hcongr, lintegral_indicator (hS.preimage measurable_pair_ds)]
  simp

private lemma msgLaw_G18_map :
    msgLaw G18 σ18 = (typeLaw G18).map (dataset G18) := by
  rw [msgLaw, jointLaw_G18_eq, Measure.map_map measurable_snd measurable_pair_ds]
  rfl

private lemma canSend_self_G18 (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    CanSend (dataset G18 t) (dataset G18 t) := by
  refine ⟨fun d => ?_, le_rfl⟩
  change 0 ≤ dataset G18 t d
  rw [dataset_G18_apply]
  split_ifs <;> linarith [ht.1]

private lemma outcomeAt_eq_of (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1)
    (hopt : ∀ m', CanSend (dataset G18 t) m' → postMean G18 β18 m' ≤ postMean G18 β18 (dataset G18 t)) :
    outcomeAt G18 β18 (dataset G18 t) = postMean G18 β18 (dataset G18 t) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, dataset G18 t, canSend_self_G18 t ht, rfl⟩
    · rintro _ ⟨m', hm', rfl⟩
      exact hopt m' hm'
  · apply le_csSup
    · refine ⟨postMean G18 β18 (dataset G18 t), ?_⟩
      rintro _ ⟨m', hm', rfl⟩
      exact hopt m' hm'
    · exact ⟨dataset G18 t, canSend_self_G18 t ht, rfl⟩

private lemma imitEq_G18 : IsImitationEq G18 σ18 β18 := by
  have hbel : ∀ m, IsBeliefVec (β18 m) := fun m => by
    unfold β18; split_ifs <;> [exact e1_belief; exact e0_belief]
  have hopt_all : ∀ t : ℝ × Fin 2, t.1 ∈ Set.Icc (0 : ℝ) 1 →
      ∀ m', CanSend (dataset G18 t) m' → postMean G18 β18 m' ≤ postMean G18 β18 (dataset G18 t) := by
    intro t ht m' hm'
    rcases t with ⟨μ, j⟩
    rcases j with ⟨_ | _ | n, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl; rw [hj0]
      have h0 : ¬ ((dataset G18 (μ, 0)) 0 = 0 ∧ 0 < (dataset G18 (μ, 0)) 1) := by
        simp [dataset_G18_apply]
      have hm1 : m' 1 = 0 := by
        have a := hm'.1 1; have b := hm'.2 1
        change 0 ≤ m' 1 at a; change m' 1 ≤ dataset G18 (μ, 0) 1 at b
        rw [dataset_G18_apply] at b; simp at b; linarith
      have hm_not : ¬ (m' 0 = 0 ∧ 0 < m' 1) := fun h => by linarith [h.2]
      rw [postMean_G18, postMean_G18]
      simp [β18, h0, hm_not, e0]
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl; rw [hj1]
      by_cases hμ : 0 < μ
      · have h01 : (dataset G18 (μ, 1)) 0 = 0 ∧ 0 < (dataset G18 (μ, 1)) 1 := by
          simp [dataset_G18_apply, hμ]
        rw [postMean_G18, postMean_G18]
        simp only [β18, if_pos h01, e1]
        split_ifs <;> norm_num [e0, e1]
      · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ) ht.1
        have hm'eq : m' = dataset G18 (μ, 1) := by
          funext d
          have a := hm'.1 d; have b := hm'.2 d; simp only [Pi.zero_apply] at a
          change m' d ≤ dataset G18 (μ, 1) d at b
          rw [dataset_G18_apply] at b ⊢; simp only [hμ0] at b ⊢
          split_ifs at b ⊢ <;> linarith
        rw [hm'eq]
    · omega
  refine ⟨⟨isMarkov_σ18, hbel, ⟨measurable_β18, ?_⟩, ?_⟩, ?_⟩
  · -- BayesConsistent G18 σ18 β18
    intro j A hA
    have hset_meas : MeasurableSet {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
      ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter
        (hA.preimage measurable_snd)
    have hofReal : Measurable fun m => ENNReal.ofReal (β18 m j) :=
      ENNReal.measurable_ofReal.comp (measurable_β18 j)
    have hpre_meas1 : MeasurableSet ((fun t : ℝ × Fin 2 => (t, dataset G18 t)) ⁻¹'
        {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A}) :=
      hset_meas.preimage measurable_pair_ds
    have hm0 : Measurable (fun μ : ℝ => (μ, (0 : Fin 2))) := measurable_id.prodMk measurable_const
    have hm1 : Measurable (fun μ : ℝ => (μ, (1 : Fin 2))) := measurable_id.prodMk measurable_const
    have hcomp_meas : Measurable fun x => ENNReal.ofReal (β18 (dataset G18 x) j) :=
      hofReal.comp measurable_dataset_G18
    rw [jointLaw_G18_eq, Measure.map_apply measurable_pair_ds hset_meas,
      msgLaw_G18_map, setLIntegral_map hA hofReal measurable_dataset_G18,
      typeLaw_G18_eq]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      lintegral_add_measure, lintegral_smul_measure,
      Measure.restrict_add, Measure.restrict_smul]
    rw [Measure.map_apply hm0 hpre_meas1, Measure.map_apply hm1 hpre_meas1,
      setLIntegral_map (hA.preimage measurable_dataset_G18) hcomp_meas hm0,
      setLIntegral_map (hA.preimage measurable_dataset_G18) hcomp_meas hm1]
    rcases j with ⟨_ | _ | n, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      rw [hj0]
      have hpre0 : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G18 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 0 ∧ p.2 ∈ A}) =
          (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G18 ⁻¹' A) := by
        ext μ; simp
      have hpre1 : (fun μ : ℝ => (μ, (1 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G18 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 0 ∧ p.2 ∈ A}) = ∅ := by
        ext μ; simp
      have hset0 : Set.EqOn (fun μ => ENNReal.ofReal (β18 (dataset G18 (μ, 0)) 0)) (fun _ => 1)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G18 ⁻¹' A)) := by
        intro μ _
        have hnot : ¬ ((dataset G18 (μ, 0)) 0 = 0 ∧ 0 < (dataset G18 (μ, 0)) 1) := by
          simp [dataset_G18_apply]
        dsimp only; simp [β18, hnot, e0]
      have hae1 : (fun μ => ENNReal.ofReal (β18 (dataset G18 (μ, 1)) 0)) =ᵐ[νg.restrict
          ((fun μ : ℝ => (μ, (1 : Fin 2))) ⁻¹' (dataset G18 ⁻¹' A))] fun _ => 0 := by
        filter_upwards [ae_restrict_of_ae νg_ae_Ioc] with μ hμ
        have h01 : (dataset G18 (μ, 1)) 0 = 0 ∧ 0 < (dataset G18 (μ, 1)) 1 := by
          simp [dataset_G18_apply, hμ.1]
        simp [β18, if_pos h01, e1]
      rw [hpre0, hpre1, measure_empty, mul_zero, add_zero,
        setLIntegral_congr_fun ((hA.preimage measurable_dataset_G18).preimage hm0) hset0,
        setLIntegral_one, lintegral_congr_ae hae1, lintegral_zero, mul_zero, add_zero]
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [hj1]
      have hpre0 : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G18 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 1 ∧ p.2 ∈ A}) = ∅ := by
        ext μ; simp
      have hpre1 : (fun μ : ℝ => (μ, (1 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G18 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 1 ∧ p.2 ∈ A}) =
          (fun μ : ℝ => (μ, (1 : Fin 2))) ⁻¹' (dataset G18 ⁻¹' A) := by
        ext μ; simp
      have hset0 : Set.EqOn (fun μ => ENNReal.ofReal (β18 (dataset G18 (μ, 0)) 1)) (fun _ => 0)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G18 ⁻¹' A)) := by
        intro μ _
        have hnot : ¬ ((dataset G18 (μ, 0)) 0 = 0 ∧ 0 < (dataset G18 (μ, 0)) 1) := by
          simp [dataset_G18_apply]
        dsimp only; simp [β18, hnot, e0]
      have hae1 : (fun μ => ENNReal.ofReal (β18 (dataset G18 (μ, 1)) 1)) =ᵐ[νg.restrict
          ((fun μ : ℝ => (μ, (1 : Fin 2))) ⁻¹' (dataset G18 ⁻¹' A))] fun _ => 1 := by
        filter_upwards [ae_restrict_of_ae νg_ae_Ioc] with μ hμ
        have h01 : (dataset G18 (μ, 1)) 0 = 0 ∧ 0 < (dataset G18 (μ, 1)) 1 := by
          simp [dataset_G18_apply, hμ.1]
        simp [β18, if_pos h01, e1]
      rw [hpre0, hpre1, measure_empty, mul_zero, zero_add,
        setLIntegral_congr_fun ((hA.preimage measurable_dataset_G18).preimage hm0) hset0,
        lintegral_zero, mul_zero, zero_add, lintegral_congr_ae hae1, lintegral_one,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    · omega
  · -- SenderOptimal
    intro t ht
    have hnotin : dataset G18 t ∉ {m : Fin 2 → ℝ | ¬ (CanSend (dataset G18 t) m ∧
        ∀ m', CanSend (dataset G18 t) m' → postMean G18 β18 m' ≤ postMean G18 β18 m)} := by
      simp only [Set.mem_ofPred_eq, not_not]
      exact ⟨canSend_self_G18 t ht, hopt_all t ht⟩
    have hsub : {m : Fin 2 → ℝ | ¬ (CanSend (dataset G18 t) m ∧
        ∀ m', CanSend (dataset G18 t) m' → postMean G18 β18 m' ≤ postMean G18 β18 m)} ⊆
        {dataset G18 t}ᶜ := fun m hm hmeq => hnotin (hmeq ▸ hm)
    refine measure_mono_null hsub ?_
    rw [σ18, Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  · -- IsImitationEq extra clauses
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · have hnotin : dataset G18 t ∉ (completeDatasets G18)ᶜ := by
        simp only [Set.mem_compl_iff, not_not, completeDatasets, Set.mem_ofPred_eq]
        exact ⟨t.1, ht, t.2, rfl⟩
      have hsub : (completeDatasets G18)ᶜ ⊆ {dataset G18 t}ᶜ := fun m hm hmeq => hnotin (hmeq ▸ hm)
      refine measure_mono_null hsub ?_
      rw [σ18, Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    · intro hlt
      exfalso
      rw [outcomeAt_eq_of t ht (hopt_all t ht), postMean_G18] at hlt
      rcases t with ⟨μ, j⟩
      fin_cases j
      · have hnot : ¬ ((dataset G18 (μ, 0)) 0 = 0 ∧ 0 < (dataset G18 (μ, 0)) 1) := by
          simp [dataset_G18_apply]
        change G18.θ 0 < β18 (dataset G18 (μ, 0)) 1 at hlt
        rw [β18, if_neg hnot] at hlt
        norm_num [G18, e0] at hlt
      · change G18.θ 1 < β18 (dataset G18 (μ, 1)) 1 at hlt
        unfold β18 at hlt
        split_ifs at hlt <;> norm_num [G18, e0, e1] at hlt
    · intro _
      rfl

end Counterexample18

theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G : Game J D) (hG : GeneralData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (v : ℝ) (hv : (∃ i : Fin J, G.θ i < v) ∧ ∃ i : Fin J, v ≤ G.θ i) (M : Set (D → ℝ))
    (hpos : 0 < typeLaw G (upperSet G (frontier G β v) \ upperSet G M)),
    v ≤ poolValue G (upperSet G (frontier G β v) \ upperSet G M)) := by
  intro H
  have hv : (∃ i : Fin 2, G18.θ i < (1 / 2 : ℝ)) ∧ ∃ i : Fin 2, (1 / 2 : ℝ) ≤ G18.θ i :=
    ⟨⟨0, by simp [G18]⟩, ⟨1, by simp [G18]; norm_num⟩⟩
  have hu_pos : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ uhat G18 β18 1 μ := by
    intro μ hμ
    have h01 : (dataset G18 (μ, 1)) 0 = 0 ∧ 0 < (dataset G18 (μ, 1)) 1 := by
      simp [dataset_G18_apply, hμ.1]
    have hopt : ∀ m', CanSend (dataset G18 (μ, 1)) m' →
        postMean G18 β18 m' ≤ postMean G18 β18 (dataset G18 (μ, 1)) := by
      intro m' _
      rw [postMean_G18, postMean_G18]
      simp only [β18, if_pos h01, e1]
      split_ifs <;> norm_num [e0, e1]
    unfold uhat
    rw [outcomeAt_eq_of (μ, 1) (Set.Ioc_subset_Icc_self hμ) hopt, postMean_G18]
    simp only [β18, if_pos h01, e1]
    norm_num
  have hu_zero : uhat G18 β18 1 0 < (1 / 2 : ℝ) := by
    have hopt0 : ∀ m', CanSend (dataset G18 (0, 1)) m' →
        postMean G18 β18 m' ≤ postMean G18 β18 (dataset G18 (0, 1)) := by
      intro m' hm'
      have hm'eq : m' = dataset G18 (0, 1) := by
        funext d
        have a := hm'.1 d; have b := hm'.2 d; simp only [Pi.zero_apply] at a
        change m' d ≤ dataset G18 (0, 1) d at b
        rw [dataset_G18_apply] at b ⊢
        split_ifs at b ⊢ <;> linarith
      rw [hm'eq]
    unfold uhat
    rw [outcomeAt_eq_of (0, 1) ⟨le_rfl, zero_le_one⟩ hopt0, postMean_G18]
    have hnot : ¬ ((dataset G18 (0, 1)) 0 = 0 ∧ 0 < (dataset G18 (0, 1)) 1) := by
      simp [dataset_G18_apply]
    simp [β18, hnot, e0]
  have hS_eq : {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ≤ uhat G18 β18 1 μ} = Set.Ioc (0 : ℝ) 1 := by
    ext μ
    constructor
    · rintro ⟨hμ, hle⟩
      refine ⟨lt_of_le_of_ne hμ.1 ?_, hμ.2⟩
      rintro rfl
      linarith
    · intro hμ
      exact ⟨Set.Ioc_subset_Icc_self hμ, hu_pos μ hμ⟩
  have hbur : burden G18 β18 1 (1 / 2) = (0 : WithTop ℝ) := by
    unfold burden
    rw [hS_eq, if_pos ⟨1, zero_lt_one, le_rfl⟩, csInf_Ioc zero_lt_one]
    rfl
  have hzero_fr : (0 : Fin 2 → ℝ) ∈ frontier G18 β18 (1 / 2) :=
    ⟨1, 0, hbur, by ext d; simp⟩
  have hT_eq : upperSet G18 (frontier G18 β18 (1 / 2)) \ upperSet G18 ∅ =
      {t : ℝ × Fin 2 | t.1 ∈ Set.Icc (0 : ℝ) 1} := by
    ext t
    simp only [Set.mem_sdiff, upperSet, Set.mem_empty_iff_false, false_and, exists_false,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ht, _⟩, _⟩; exact ht
    · intro ht
      refine ⟨⟨ht, 0, hzero_fr, ⟨le_rfl, fun d => ?_⟩⟩, by simp⟩
      change 0 ≤ dataset G18 t d
      rw [dataset_G18_apply]
      split_ifs <;> linarith [ht.1]
  have hν_Icc : νg (Set.Icc (0 : ℝ) 1) = 1 := by
    have hle : νg (Set.Ioc (0 : ℝ) 1) ≤ νg (Set.Icc (0 : ℝ) 1) :=
      measure_mono Set.Ioc_subset_Icc_self
    have hIoc1 : νg (Set.Ioc (0 : ℝ) 1) = 1 := by
      have hc : νg (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp νg_ae_Ioc
      have := measure_add_measure_compl (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc (μ := νg)
      rw [hc, add_zero, νg_univ] at this
      exact this
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans νg_univ.le) (hIoc1 ▸ hle)
  have hm0 : Measurable (fun μ : ℝ => (μ, (0 : Fin 2))) := measurable_id.prodMk measurable_const
  have hm1 : Measurable (fun μ : ℝ => (μ, (1 : Fin 2))) := measurable_id.prodMk measurable_const
  have hsT : MeasurableSet {t : ℝ × Fin 2 | t.1 ∈ Set.Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage measurable_fst
  have hs1 : MeasurableSet ({t : ℝ × Fin 2 | t.1 ∈ Set.Icc (0 : ℝ) 1} ∩ {t | t.2 = 1}) :=
    hsT.inter (measurableSet_eq.preimage measurable_snd)
  have htl_T : typeLaw G18 {t : ℝ × Fin 2 | t.1 ∈ Set.Icc (0 : ℝ) 1} = 1 := by
    rw [typeLaw_G18_eq, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.map_apply hm0 hsT, Measure.map_apply hm1 hsT]
    have h0 : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' {t : ℝ × Fin 2 | t.1 ∈ Set.Icc 0 1} = Set.Icc 0 1 := rfl
    have h1 : (fun μ : ℝ => (μ, (1 : Fin 2))) ⁻¹' {t : ℝ × Fin 2 | t.1 ∈ Set.Icc 0 1} = Set.Icc 0 1 := rfl
    rw [h0, h1, hν_Icc, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have htl_1 : typeLaw G18 ({t : ℝ × Fin 2 | t.1 ∈ Set.Icc (0 : ℝ) 1} ∩ {t | t.2 = 1}) =
      ENNReal.ofReal (1 / 4) := by
    rw [typeLaw_G18_eq, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.map_apply hm0 hs1, Measure.map_apply hm1 hs1]
    have h0 : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' ({t : ℝ × Fin 2 | t.1 ∈ Set.Icc 0 1} ∩ {t | t.2 = 1}) = ∅ := by
      ext μ; simp
    have h1 : (fun μ : ℝ => (μ, (1 : Fin 2))) ⁻¹' ({t : ℝ × Fin 2 | t.1 ∈ Set.Icc 0 1} ∩ {t | t.2 = 1}) = Set.Icc 0 1 := by
      ext μ; simp
    rw [h0, measure_empty, mul_zero, zero_add, h1, hν_Icc, mul_one]
  have hpos : 0 < typeLaw G18 (upperSet G18 (frontier G18 β18 (1 / 2)) \ upperSet G18 ∅) := by
    rw [hT_eq, htl_T]; exact zero_lt_one
  have hle := H G18 G18_general σ18 β18 imitEq_G18 (1 / 2) hv ∅ hpos
  rw [hT_eq, poolValue, Fin.sum_univ_two, htl_T, htl_1] at hle
  simp only [G18, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, one_mul, zero_add, ENNReal.toReal_one, div_one] at hle
  rw [ENNReal.toReal_ofReal (by norm_num)] at hle
  norm_num at hle
