-- Prove2me | solution 1 for PriorAgnosticIC.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:56:31.11648+00:00
-- url     : https://prove2.me/submissions/b22b99ef-ff9b-4239-bc7a-7152853637d2

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
import Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp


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

private lemma cube {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)}
    (h : IsRewardLaw μ ν) : ∀ᵐ u ∂Measure.pi (fun t => (ν t : Measure (A → ℝ))),
      ∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro t
  exact (Measure.tendsto_eval_ae_ae (μ := fun j => (ν j : Measure (A → ℝ))) (i := t)).eventually (h.1 t)

private lemma cube_int {ν : ProbabilityMeasure (A → ℝ)}
    (h : ∀ᵐ u ∂(ν : Measure (A → ℝ)), ∀ a, u a ∈ Set.Icc (0 : ℝ) 1)
    {f : (A → ℝ) → ℝ} (hf : Continuous f) : Integrable f (ν : Measure (A → ℝ)) := by
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h] with p hp
  exact hc _ ⟨fun a => (hp a).1, fun a => (hp a).2⟩

private lemma lastStep {μ : Fin (T+1) → A → ℝ} {ν : Fin (T+1) → ProbabilityMeasure (A → ℝ)}
    (h : IsRewardLaw μ ν) (alg : BanditAlg A)
    (F : (Fin (T+1) → A → ℝ) → (Fin (T+1) → A) → ℝ)
    (hf : ∀ I, Continuous fun x => F x I) :
    transcriptExp alg ν F = ∫ u, ∑ I : Fin T → A, seqProb alg u I *
      ∑ a, alg.prob T I (fun t => u t (I t)) a *
        ∫ x, F (Fin.snoc u x) (Fin.snoc I a) ∂(ν (Fin.last T) : Measure (A → ℝ))
        ∂Measure.pi (fun t : Fin T => (ν t.castSucc : Measure (A → ℝ))) := by
  have e := (measurePreserving_piFinSuccAbove (fun t => (ν t : Measure (A → ℝ))) (Fin.last T)).symm
  have hi := avg_int alg measurable_id measurable_id (cube h) F hf
  have hi' := (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  unfold transcriptExp
  rw [← e.integral_comp']
  refine (integral_prod_symm _ hi').trans ?_
  simp only [Function.comp_apply, id_eq]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last',
    Fin.succAbove_last]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hm (I : Fin T → A) (a : A) : Integrable (fun x => F (Fin.snoc u x) (Fin.snoc I a))
      (ν (Fin.last T) : Measure (A → ℝ)) := by
    refine cube_int (h.1 _) ((hf _).comp ?_)
    apply continuous_pi
    intro t
    cases t using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_id
    | cast i => simp only [Fin.snoc_castSucc]; exact continuous_const
  change (∫ x, ∑ I, seqProb alg (Fin.snoc u x) I * F (Fin.snoc u x) I
    ∂(ν (Fin.last T) : Measure (A → ℝ))) = _
  simp only [splitSeq alg, Fin.snoc_castSucc]
  rw [integral_finsetSum _ (fun I _ => (integrable_finsetSum _ (fun a _ =>
    (hm I a).const_mul (alg.prob T I (fun t => u t (I t)) a))).const_mul (seqProb alg u I))]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun a _ =>
    (hm I a).const_mul (alg.prob T I (fun t => u t (I t)) a))]
  simp_rw [integral_const_mul]

private lemma unbiased {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)}
    (h : IsRewardLaw μ ν) (alg : BanditAlg A) (ϕ : A → A) (D : Fin T → ℝ) :
    transcriptExp alg ν (fun u I => ∑ t, D t * ((μ t (ϕ (I t)) - μ t (I t)) -
      (u t (ϕ (I t)) - u t (I t)))) = 0 := by
  induction T with
  | zero => simp [transcriptExp]
  | succ T ih =>
    have h' : IsRewardLaw (fun t : Fin T => μ t.castSucc) (fun t => ν t.castSucc) :=
      ⟨fun _ => h.1 _, fun _ => h.2 _⟩
    rw [lastStep h alg _ (fun I => by fun_prop), ← ih h' (fun t => D t.castSucc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    refine Finset.sum_congr rfl fun I _ => congrArg (fun x => seqProb alg u I * x) ?_
    let S := ∑ t : Fin T, D t.castSucc * ((μ t.castSucc (ϕ (I t)) - μ t.castSucc (I t)) -
      (u t (ϕ (I t)) - u t (I t)))
    calc
      _ = ∑ a, alg.prob T I (fun t => u t (I t)) a * S := by
        refine Finset.sum_congr rfl fun a _ => congrArg (fun x => alg.prob T I (fun t => u t (I t)) a * x) ?_
        simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        rw [integral_add (integrable_const _) (cube_int (h.1 _) (by fun_prop)),
          integral_const_mul, integral_sub (integrable_const _) (cube_int (h.1 _) (by fun_prop)),
          integral_sub (cube_int (h.1 _) (f := fun x => x (ϕ a)) (by fun_prop))
            (cube_int (h.1 _) (f := fun x => x a) (by fun_prop)), h.2, h.2]
        simp [S]
      _ = S := by rw [← Finset.sum_mul, alg.prob_sum_one, one_mul]

theorem solution {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (D : Fin T → ℝ) (hD : IsTemporalBelief D) (μ : Fin T → A → ℝ)
    (ν : Fin T → ProbabilityMeasure (A → ℝ)) (hν : IsRewardLaw μ ν) (alg : BanditAlg A)
    (ϕ : A → A) :
    transcriptExp alg ν (fun _ I => ∑ t, D t * (μ t (ϕ (I t)) - μ t (I t))) =
        transcriptExp alg ν (fun u I => ∑ t, D t * (u t (ϕ (I t)) - u t (I t))) ∧
      transcriptExp alg ν (fun u I => ∑ t, D t * (u t (ϕ (I t)) - u t (I t))) ≤
        transcriptExp alg ν (fun u I => swapRegret D u I) := by
  have hm := avg_int alg measurable_id measurable_id (cube hν)
    (fun _ I => ∑ t, D t * (μ t (ϕ (I t)) - μ t (I t))) (fun _ => continuous_const)
  have hu := avg_int alg measurable_id measurable_id (cube hν)
    (fun u I => ∑ t, D t * (u t (ϕ (I t)) - u t (I t))) (fun _ => by fun_prop)
  constructor
  · apply sub_eq_zero.mp
    unfold transcriptExp
    refine (integral_sub hm hu).symm.trans ?_
    rw [← unbiased hν alg ϕ D]
    simp only [id_eq]
    simp only [transcriptExp, mul_sub, Finset.sum_sub_distrib]
  · refine integral_mono hu (avg_int alg measurable_id measurable_id (cube hν)
      (fun u I => swapRegret D u I) (fun I => by unfold swapRegret; exact Continuous.finset_sup'_apply _ (fun _ _ => by fun_prop))) ?_
    intro u
    exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun f : A → A => ∑ t, D t * (u t (f (I t)) - u t (I t)))
        (Finset.mem_univ ϕ)) (seq_nn alg _ _)
