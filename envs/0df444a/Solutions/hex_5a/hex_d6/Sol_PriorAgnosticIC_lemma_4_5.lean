-- Prove2me | solution 1 for PriorAgnosticIC.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:58:11.320192+00:00
-- url     : https://prove2.me/submissions/a380e234-f336-47ac-b03d-df5e222cf2c1

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41

import Theorems.hex_6c.hex_87.Thm_PriorAgnosticIC_lemma_4_1
import Theorems.hex_bd.hex_df.Thm_PriorAgnosticIC_lemma_4_3

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory ProbabilityTheory PriorAgnosticIC

variable {A : Type*} [Fintype A] {T : ℕ}

private lemma seq_nn (alg : BanditAlg A) (u : Fin T → A → ℝ) (I : Fin T → A) :
    0 ≤ seqProb alg u I :=
  Finset.prod_nonneg fun _ _ => alg.prob_nonneg _ _ _ _

private lemma splitSeq (alg : BanditAlg A) (u : Fin (T+1) → A → ℝ) (F : (Fin (T+1) → A) → ℝ) :
    ∑ I, seqProb alg u I * F I =
      ∑ I : Fin T → A, seqProb alg (fun t => u t.castSucc) I *
        ∑ a, alg.prob T I (fun t => u t.castSucc (I t)) a * F (Fin.snoc I a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T+1) => A)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc]
  congr 1
  unfold seqProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    change alg.prob t (fun s => (Fin.snoc I a : Fin (T+1) → A) (Fin.castLE t.isLt.le s).castSucc)
      (fun s => u (Fin.castLE t.isLt.le s).castSucc ((Fin.snoc I a : Fin (T+1) → A) (Fin.castLE t.isLt.le s).castSucc))
      ((Fin.snoc I a : Fin (T+1) → A) t.castSucc) = _
    simp only [Fin.snoc_castSucc]
  · change alg.prob T (fun s => (Fin.snoc I a : Fin (T+1) → A) s.castSucc)
      (fun s => u s.castSucc ((Fin.snoc I a : Fin (T+1) → A) s.castSucc)) ((Fin.snoc I a : Fin (T+1) → A) (Fin.last T)) = _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma seq_sum (alg : BanditAlg A) (u : Fin T → A → ℝ) :
    ∑ I, seqProb alg u I = 1 := by
  induction T with
  | zero => simp [seqProb]
  | succ T ih =>
    simpa only [mul_one, alg.prob_sum_one, ih] using splitSeq alg u (fun _ => 1)

private lemma seq_meas (alg : BanditAlg A) (I : Fin T → A) :
    Measurable (fun u => seqProb alg u I) := by
  unfold seqProb
  refine Finset.measurable_prod _ fun t _ => ?_
  exact (alg.prob_measurable _ _ _).comp (measurable_pi_lambda _ fun s =>
    (measurable_pi_apply _).comp (measurable_pi_apply _))

private lemma seq_le (alg : BanditAlg A) (u : Fin T → A → ℝ) (I : Fin T → A) :
    seqProb alg u I ≤ 1 := by
  unfold seqProb
  refine Finset.prod_le_one (fun _ _ => alg.prob_nonneg _ _ _ _) fun t _ => ?_
  exact (Finset.single_le_sum (f := alg.prob t (fun s => I (Fin.castLE t.isLt.le s))
    (fun s => u (Fin.castLE t.isLt.le s) (I (Fin.castLE t.isLt.le s))))
    (fun _ _ => alg.prob_nonneg _ _ _ _) (Finset.mem_univ (I t))).trans
      (alg.prob_sum_one _ _ _).le

private lemma avg_int {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (alg : BanditAlg A) {u v : Ω → Fin T → A → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hb : ∀ᵐ p ∂Q, ∀ t a, v p t a ∈ Set.Icc (0 : ℝ) 1)
    (F : (Fin T → A → ℝ) → (Fin T → A) → ℝ) (hf : ∀ I, Continuous fun x => F x I) :
    Integrable (fun p => ∑ I, seqProb alg (u p) I * F (v p) I) Q := by
  refine integrable_finsetSum _ fun I _ => ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin T → A → ℝ)) (b := 1)).exists_bound_of_continuousOn (hf I).continuousOn
  refine Integrable.of_bound (((seq_meas alg I).comp hu).mul
    ((hf I).measurable.comp hv)).aestronglyMeasurable C ?_
  filter_upwards [hb] with p hp
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (seq_nn alg _ I)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (seq_le alg _ I)).trans
    (hC _ ⟨fun t a => (hp t a).1, fun t a => (hp t a).2⟩)

private lemma first_ae {P : Measure (Fin T → A → ℝ)} [IsProbabilityMeasure P]
    {κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)} [IsMarkovKernel κ]
    {p : (Fin T → A → ℝ) → Prop} (h : ∀ᵐ μ ∂P, p μ) : ∀ᵐ z ∂(P ⊗ₘ κ), p z.1 := by
  apply ae_of_ae_map measurable_fst.aemeasurable
  change ∀ᵐ μ ∂(P ⊗ₘ κ).fst, p μ
  rwa [Measure.fst_compProd]

private lemma cube {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)}
    (h : IsRewardLaw μ ν) : ∀ᵐ u ∂Measure.pi (fun t => (ν t : Measure (A → ℝ))),
      ∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro t
  exact (Measure.tendsto_eval_ae_ae (μ := fun j => (ν j : Measure (A → ℝ))) (i := t)).eventually (h.1 t)

private noncomputable def mass [DecidableEq A] (D : Fin T → ℝ) (a : A) (I : Fin T → A) : ℝ :=
  ∑ t, D t * (if I t = a then 1 else 0)

private lemma gain_le [DecidableEq A] [Nonempty A] {D : Fin T → ℝ} (hD : IsTemporalBelief D)
    {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)} (hν : IsRewardLaw μ ν)
    {alg : BanditAlg A} {R : ℝ} (hR : ExtRegretGuarantee alg D R) (a : A) :
    transcriptExp alg ν (fun _ I => ∑ t, D t * (μ t a - μ t (I t))) ≤ R := by
  refine (lemma_4_3 D hD μ ν hν alg (fun _ => a)).1.le.trans ?_
  have hi := avg_int alg measurable_id measurable_id (cube hν)
    (fun u I => ∑ t, D t * (u t a - u t (I t))) (fun _ => by fun_prop)
  refine (integral_mono_ae hi (integrable_const R) ?_).trans (by simp)
  filter_upwards [cube hν] with u hu
  refine le_trans ?_ (hR u hu)
  exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
    (Finset.le_sup' (f := fun b => ∑ t, D t * (u t b - u t (I t))) (Finset.mem_univ a)) (seq_nn alg _ _)

private lemma lower [DecidableEq A] [Nonempty A] {α Δ ρ d C c R : ℝ}
    {P : Measure (Fin T → A → ℝ)} {κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)}
    {D : Fin T → ℝ} {alg : BanditAlg A} (hP : IsRewardBelief P) (hκ : IsRewardModel κ)
    (hD : IsTemporalBelief D) (h41 : Assumption41 P D α Δ) (h42 : Assumption42 P ρ)
    (hR : ExtRegretGuarantee alg D R) (hd : 0 < d) (hc : 0 ≤ c) (hα : 0 < α) (a : A)
    (hg : ∀ μ : Fin T → A → ℝ, (∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1) → IsRhoSlow μ ρ →
      (Δ : WithTop ℝ) ≤ gap D μ a → ∀ I, d - C ≤ (∑ t, D t * (μ t a - μ t (I t))) + d * mass D a I) :
    α * (1 - (R + c + C) / d) ≤ recProb alg P κ D a := by
  let _ := hP.1
  let _ := hκ.1
  let S := {μ | (Δ : WithTop ℝ) ≤ gap D μ a}
  have hS : MeasurableSet S := by
    simp only [S, gap, Finset.le_inf_iff, WithTop.coe_le_coe, Set.ofPred_forall]
    exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop)
  let q := fun u : Fin T → A → ℝ => ∑ I, seqProb alg u I * mass D a I
  have hq (u) : 0 ≤ q u := Finset.sum_nonneg fun I _ => mul_nonneg (seq_nn alg _ _)
    (Finset.sum_nonneg fun t _ => mul_nonneg (hD.1 t) (by split <;> norm_num))
  let b := 1 - (R + c + C) / d
  by_cases hb : 0 ≤ b
  · have hi : Integrable (fun p => q p.2) (P ⊗ₘ κ) :=
      avg_int alg measurable_snd measurable_fst (first_ae (κ := κ) hP.2)
        (fun _ => mass D a) (fun _ => continuous_const)
    change α * b ≤ ∫ p, q p.2 ∂(P ⊗ₘ κ)
    rw [Measure.integral_compProd hi]
    calc
      _ ≤ P.real S * b := mul_le_mul_of_nonneg_right (h41 a) hb
      _ = ∫ μ, S.indicator (fun _ => b) μ ∂P := by rw [integral_indicator_const b hS, smul_eq_mul]
      _ ≤ _ := by
        unfold Measure.compProd at hi
        refine integral_mono_ae ((integrable_const b).indicator hS) hi.integral_compProd ?_
        filter_upwards [hP.2, h42] with μ hm hs
        by_cases e : μ ∈ S
        · rw [Set.indicator_of_mem e]
          obtain ⟨ν, hν, eq⟩ := hκ.2 μ hm
          change b ≤ ∫ u, q u ∂κ μ
          rw [eq]
          let G := fun I : Fin T → A => ∑ t, D t * (μ t a - μ t (I t))
          let Q := Measure.pi fun t => (ν t : Measure (A → ℝ))
          have hg' : Integrable (fun u => ∑ I, seqProb alg u I * G I) Q :=
            avg_int alg measurable_id measurable_id (cube hν) (fun _ => G) (fun _ => continuous_const)
          have hq' : Integrable q Q := avg_int alg measurable_id measurable_id (cube hν)
            (fun _ => mass D a) (fun _ => continuous_const)
          have h : d - C ≤ (∫ u, ∑ I, seqProb alg u I * G I ∂Q) + d * ∫ u, q u ∂Q := by
            rw [← integral_const_mul, ← integral_add hg' (hq'.const_mul d)]
            have he : (∫ _ : Fin T → A → ℝ, d - C ∂Q) = d - C := by simp [Q]
            rw [← he]
            refine integral_mono (integrable_const _) (hg'.add (hq'.const_mul d)) ?_
            intro u
            simp only [q, Finset.mul_sum, ← Finset.sum_add_distrib]
            calc
              _ = ∑ I, seqProb alg u I * (d - C) := by rw [← Finset.sum_mul, seq_sum, one_mul]
              _ ≤ _ := by
                refine Finset.sum_le_sum fun I _ => ?_
                rw [mul_left_comm d, ← mul_add]
                exact mul_le_mul_of_nonneg_left (hg μ hm hs e I) (seq_nn alg _ _)
          have hle : (∫ u, ∑ I, seqProb alg u I * G I ∂Q) ≤ R := gain_le hD hν hR a
          change 1 - (R + c + C) / d ≤ ∫ u, q u ∂Q
          rw [sub_le_comm, le_div_iff₀ hd]
          linarith
        · rw [Set.indicator_of_notMem e]
          exact integral_nonneg hq
  · exact (mul_nonpos_of_nonneg_of_nonpos hα.le (le_of_not_ge hb)).trans (integral_nonneg fun p => hq p.2)

theorem solution {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (α Δ ρ : ℝ) (hα : 0 < α) (hΔ : 0 < Δ)
    (P : Measure (Fin T → A → ℝ)) (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → ℝ) (hP : IsRewardBelief P) (hκ : IsRewardModel κ) (hD : IsTemporalBelief D)
    (h41 : Assumption41 P D α Δ) (h42 : Assumption42 P ρ)
    (alg : BanditAlg A) (R : ℝ) (hR : ExtRegretGuarantee alg D R)
    (hΔt : 0 < Δ - 2 * ρ * psiMax D) (a : A) :
    α * (1 - (R + 2 * Real.sqrt (2 * W2 D * Real.log (2 * (Fintype.card A : ℝ)))) /
        (Δ - 2 * ρ * psiMax D)) ≤ recProb alg P κ D a := by
  have h := lower (C := 0) (c := 2 * Real.sqrt (2 * W2 D * Real.log (2 * (Fintype.card A : ℝ))))
    hP hκ hD h41 h42 hR hΔt (by positivity) hα a
  rw [add_zero] at h
  apply h
  intro μ hm hs hg I
  let d := Δ - 2 * ρ * psiMax D
  rw [sub_zero]
  unfold mass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    d = ∑ t, D t * d := by rw [← Finset.sum_mul, hD.2, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases e : I t = a
      · rw [if_pos e, e]; simp [d, mul_comm]
      rw [if_neg e, mul_zero, mul_zero, add_zero]
      by_cases hz : D t = 0
      · simp [hz]
      have ht : t ∈ supportHull D := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨t, le_rfl, hz⟩, t, le_rfl, hz⟩
      have hn : (supportHull D).Nonempty := ⟨t, ht⟩
      have hle : ρ * psiD D t ≤ ρ * psiMax D := by
        rw [psiMax, dif_pos hn]
        by_cases hr : 0 ≤ ρ
        · exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := psiD D) ht) hr
        · have hT : T ≤ 1 := by
            by_contra! e
            exact hr ((abs_nonneg _).trans (hs ⟨0, by omega⟩ ⟨1, by omega⟩ rfl a))
          obtain ⟨s, _, he⟩ := Finset.exists_mem_eq_sup' hn (psiD D)
          rw [he, show s = t by omega]
      have hb := WithTop.coe_le_coe.mp (hg.trans (lemma_4_1 ρ μ hm hs D hD a _ (Ne.symm e) t))
      apply mul_le_mul_of_nonneg_left _ (hD.1 t)
      dsimp [d]
      linarith
