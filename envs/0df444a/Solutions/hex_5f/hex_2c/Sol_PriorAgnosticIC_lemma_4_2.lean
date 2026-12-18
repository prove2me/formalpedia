-- Prove2me | solution 1 for PriorAgnosticIC.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:58:11.322502+00:00
-- url     : https://prove2.me/submissions/77c4222f-5d44-4c33-9179-029b030b6ea7

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
import Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax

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

private lemma seq_sum (alg : BanditAlg A) (u : Fin T → A → ℝ) :
    ∑ I, seqProb alg u I = 1 := by
  induction T with
  | zero => simp [seqProb]
  | succ T ih =>
    simpa only [mul_one, alg.prob_sum_one, ih] using splitSeq alg u (fun _ => 1)

private lemma comparator [Nonempty A] (D : Fin T → ℝ) (μ : Fin T → A → ℝ) :
    ∃ a : A, ∀ I, pseudoRegret D μ I = ∑ t, D t * (μ t a - μ t (I t)) := by
  obtain ⟨a, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => ∑ t, D t * μ t a)
  refine ⟨a, fun I => le_antisymm (Finset.sup'_le _ _ fun b _ => ?_)
    (Finset.le_sup' (f := fun c => ∑ t, D t * (μ t c - μ t (I t))) (Finset.mem_univ a))⟩
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← h]
  gcongr
  exact Finset.le_sup' (f := fun c => ∑ t, D t * μ t c) (Finset.mem_univ b)

private noncomputable def factor (z : ℝ) (m : A → ℝ) (a b : A) (x : A → ℝ) : ℝ :=
  Real.exp (z * ((m a - m b) - (x a - x b)) - z ^ 2 / 2)

private lemma factor_bound {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)}
    (h : IsRewardLaw μ ν) (t : Fin T) (z : ℝ) (a b : A) :
    (∫ x, factor z (μ t) a b x ∂(ν t : Measure (A → ℝ))) ≤ 1 := by
  let X := fun x : A → ℝ => x b - x a
  have hx : ∀ᵐ x ∂(ν t : Measure (A → ℝ)), X x ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [h.1 t] with x h'
    unfold X
    constructor <;> linarith [(h' b).1, (h' b).2, (h' a).1, (h' a).2]
  have he : (∫ x, X x ∂(ν t : Measure (A → ℝ))) = μ t b - μ t a := by
    unfold X
    rw [integral_sub (cube_int (h.1 t) (by fun_prop)) (cube_int (h.1 t) (by fun_prop)), h.2, h.2]
  have hm := (hasSubgaussianMGF_of_mem_Icc (X := X) (by unfold X; fun_prop) hx).mgf_le z
  rw [he] at hm
  norm_num [mgf, Real.norm_eq_abs] at hm
  have eq (x : A → ℝ) : factor z (μ t) a b x =
      Real.exp (z * (X x - (μ t b - μ t a))) / Real.exp (z ^ 2 / 2) := by
    unfold factor X
    rw [← Real.exp_sub]
    congr 1
    ring
  simp_rw [eq]
  rw [integral_div]
  exact (div_le_one (Real.exp_pos _)).mpr hm

private noncomputable def capital (z : ℝ) (D : Fin T → ℝ) (μ : Fin T → A → ℝ) (a : A)
    (u : Fin T → A → ℝ) (I : Fin T → A) : ℝ :=
  ∏ t, factor (z * D t) (μ t) a (I t) (u t)

omit [Fintype A] in
private lemma capital_nn (z : ℝ) (D : Fin T → ℝ) (μ : Fin T → A → ℝ) (a : A)
    (u : Fin T → A → ℝ) (I : Fin T → A) : 0 ≤ capital z D μ a u I :=
  Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

private lemma capital_bound {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)}
    (h : IsRewardLaw μ ν) (alg : BanditAlg A) (a : A) (z : ℝ) (D : Fin T → ℝ) :
    transcriptExp alg ν (capital z D μ a) ≤ 1 := by
  induction T with
  | zero => simp [transcriptExp, capital, seqProb]
  | succ T ih =>
    have h' : IsRewardLaw (fun t : Fin T => μ t.castSucc) (fun t => ν t.castSucc) :=
      ⟨fun _ => h.1 _, fun _ => h.2 _⟩
    let C := capital z (fun t : Fin T => D t.castSucc) (fun t => μ t.castSucc) a
    have hi := avg_int alg measurable_id measurable_id (cube h') C
      (fun I => by unfold C capital factor; fun_prop)
    rw [lastStep h alg _ (fun I => by unfold capital factor; fun_prop)]
    refine le_trans ?_ (ih h' (fun t => D t.castSucc))
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_) hi
      (Filter.Eventually.of_forall fun u => ?_)
    · exact Finset.sum_nonneg fun I _ => mul_nonneg (seq_nn alg _ _)
        (Finset.sum_nonneg fun b _ => mul_nonneg (alg.prob_nonneg _ _ _ _)
          (integral_nonneg fun x => capital_nn _ _ _ _ _ _))
    · refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (seq_nn alg _ _)
      calc
        _ ≤ ∑ b, alg.prob T I (fun t => u t (I t)) b * C u I := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (alg.prob_nonneg _ _ _ _)
          simp only [capital, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          rw [integral_const_mul]
          exact mul_le_of_le_one_right (capital_nn z (fun t : Fin T => D t.castSucc)
            (fun t => μ t.castSucc) a u I) (factor_bound h _ _ _ _)
        _ = C u I := by rw [← Finset.sum_mul, alg.prob_sum_one, one_mul]

omit [Fintype A] in
private lemma capital_eq (z : ℝ) (D : Fin T → ℝ) (μ : Fin T → A → ℝ) (a : A)
    (u : Fin T → A → ℝ) (I : Fin T → A) :
    capital z D μ a u I = Real.exp (z * ((∑ t, D t * (μ t a - μ t (I t))) -
      (∑ t, D t * (u t a - u t (I t)))) - z ^ 2 / 2 * W2 D) := by
  unfold capital factor W2
  rw [← Real.exp_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem solution {A : Type*} [Fintype A] [Nonempty A] {T : ℕ} (D : Fin T → ℝ)
    (hD : IsTemporalBelief D) (μ : Fin T → A → ℝ) (ν : Fin T → ProbabilityMeasure (A → ℝ))
    (hν : IsRewardLaw μ ν) (alg : BanditAlg A) :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      1 - δ ≤ transcriptExp alg ν (fun u I =>
        if pseudoRegret D μ I ≤ extRegret D u I +
            2 * Real.sqrt (2 * W2 D * Real.log (2 * (Fintype.card A : ℝ) / δ))
        then 1 else 0)) ∧
    transcriptExp alg ν (fun _ I => pseudoRegret D μ I) ≤
      transcriptExp alg ν (fun u I => extRegret D u I) +
        2 * Real.sqrt (2 * W2 D * Real.log (2 * (Fintype.card A : ℝ))) := by
  classical
  obtain ⟨a, ha⟩ := comparator D μ
  have hbest (u : Fin T → A → ℝ) (I : Fin T → A) :
      (∑ t, D t * (u t a - u t (I t))) ≤ extRegret D u I :=
    Finset.le_sup' (f := fun b => ∑ t, D t * (u t b - u t (I t))) (Finset.mem_univ a)
  constructor
  · intro δ hδ hδ1
    have hw : 0 < W2 D := by
      obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := D)
        (by rw [hD.2]; norm_num)
      exact Finset.sum_pos' (fun i _ => sq_nonneg (D i)) ⟨t, ht, sq_pos_of_ne_zero hne⟩
    let K := (Fintype.card A : ℝ)
    have hk : 1 ≤ K := by
      unfold K
      exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
    let L := Real.log (2 * K / δ)
    have hl : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
    let r := Real.sqrt (2 * W2 D * L)
    have hr : r ^ 2 = 2 * W2 D * L := Real.sq_sqrt (by positivity)
    let z := r / W2 D
    have hz : 0 ≤ z := div_nonneg (Real.sqrt_nonneg _) hw.le
    let E := fun (u : Fin T → A → ℝ) (I : Fin T → A) =>
      if pseudoRegret D μ I ≤ extRegret D u I + 2 * r then (1 : ℝ) else 0
    have point (u : Fin T → A → ℝ) (I : Fin T → A) : 1 - δ * capital z D μ a u I ≤ E u I := by
      unfold E
      split
      · exact sub_le_self _ (mul_nonneg hδ.le (capital_nn _ _ _ _ _ _))
      · rename_i he
        rw [sub_nonpos, capital_eq]
        have hle : 2 * r ≤ (∑ t, D t * (μ t a - μ t (I t))) - (∑ t, D t * (u t a - u t (I t))) := by
          rw [ha I] at he
          linarith [hbest u I]
        have heq : z * (2 * r) - z ^ 2 / 2 * W2 D = 3 * L := by
          unfold z
          field_simp
          linarith
        have hmin : L ≤ z * ((∑ t, D t * (μ t a - μ t (I t))) -
            (∑ t, D t * (u t a - u t (I t)))) - z ^ 2 / 2 * W2 D := by
          linarith [mul_le_mul_of_nonneg_left hle hz]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmin) hδ.le)
        unfold L
        rw [Real.exp_log (by positivity)]
        field_simp
        linarith
    let Q := Measure.pi fun t => (ν t : Measure (A → ℝ))
    let F := fun u => ∑ I, seqProb alg u I * capital z D μ a u I
    have hi : Integrable F Q := avg_int alg measurable_id measurable_id (cube hν)
      (capital z D μ a) (fun I => by unfold capital factor; fun_prop)
    have hej : Integrable (fun u => ∑ I, seqProb alg u I * E u I) Q := by
      refine integrable_finsetSum _ fun I _ => ?_
      have hcont : Continuous fun u => extRegret D u I := by
        unfold extRegret
        exact Continuous.finset_sup'_apply _ (fun _ _ => by fun_prop)
      have hm : Measurable fun u => E u I := Measurable.ite
        (measurableSet_le measurable_const (hcont.measurable.add measurable_const)) measurable_const measurable_const
      refine Integrable.of_bound ((seq_meas alg I).mul hm).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (seq_nn alg _ _)]
      unfold E
      split <;> simp [seq_le]
    have hm : (∫ u, F u ∂Q) ≤ 1 := capital_bound hν alg a z D
    change 1 - δ ≤ ∫ u, ∑ I, seqProb alg u I * E u I ∂Q
    calc
      _ ≤ ∫ u, 1 - δ * F u ∂Q := by
        rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul]
        have ho : (∫ _ : Fin T → A → ℝ, (1 : ℝ) ∂Q) = 1 := by simp [Q]
        rw [ho]
        linarith [mul_le_mul_of_nonneg_left hm hδ.le]
      _ ≤ _ := by
        refine integral_mono ((integrable_const (1 : ℝ)).sub (hi.const_mul δ)) hej ?_
        intro u
        calc
          _ = ∑ I, seqProb alg u I * (1 - δ * capital z D μ a u I) := by
            simp only [F, mul_sub, mul_one, Finset.sum_sub_distrib, seq_sum, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun I _ => by ring
          _ ≤ _ := Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (point u I) (seq_nn alg _ _)
  · simp_rw [ha]
    refine (lemma_4_3 D hD μ ν hν alg (fun _ => a)).1.le.trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine integral_mono (avg_int alg measurable_id measurable_id (cube hν)
      (fun u I => ∑ t, D t * (u t a - u t (I t))) (fun I => by fun_prop))
      (avg_int alg measurable_id measurable_id (cube hν) (fun u I => extRegret D u I)
        (fun I => by unfold extRegret; exact Continuous.finset_sup'_apply _ (fun _ _ => by fun_prop))) ?_
    exact fun u => Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hbest u I) (seq_nn alg _ _)
