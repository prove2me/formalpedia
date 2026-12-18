-- Prove2me | solution 1 for PriorAgnosticIC.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:57:26.853771+00:00
-- url     : https://prove2.me/submissions/58004fac-186e-4c4c-952c-ef1c3b98ca74

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
import Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41

import Theorems.hex_6c.hex_87.Thm_PriorAgnosticIC_lemma_4_1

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

private lemma drift {A : Type*} {T : ℕ} {μ : Fin T → A → ℝ} {ρ : ℝ}
    (h : IsRhoSlow μ ρ) (a : A) (t s : Fin T) :
    |μ s a - μ t a| ≤ ρ * |(t.val : ℝ) - s.val| := by
  suffices step : ∀ i j : Fin T, i ≤ j → |μ j a - μ i a| ≤ ρ * (j.val - (i.val : ℝ)) by
    rcases le_total t s with hle | hle
    · rw [abs_sub_comm (t.val : ℝ), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle : (t.val : ℝ) ≤ s.val))]
      exact step t s hle
    · rw [abs_sub_comm (μ s a), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle : (s.val : ℝ) ≤ t.val))]
      exact step s t hle
  obtain _ | T := T
  · exact Fin.elim0 t
  intro i j hij
  induction j using Fin.induction with
  | zero => obtain rfl := le_antisymm hij (Fin.zero_le _); simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hij
    · simp
    have hj := ih (show i.val ≤ j.val from Nat.le_of_lt_succ hij)
    have ha := h j.castSucc j.succ rfl a
    refine (abs_sub_le _ (μ j.castSucc a) _).trans ((add_le_add ha hj).trans ?_)
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem solution {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ} (ρ : ℝ)
    (D : Fin T → ℝ) (hD : IsTemporalBelief D) (P : Measure (Fin T → A → ℝ))
    (hP : IsRewardBelief P) (h42 : Assumption42 P ρ) :
    (∀ μ : Fin T → A → ℝ, (∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1) → IsRhoSlow μ ρ →
      ∀ I : Fin T → A, pseudoSwapRegret D μ I ≤ pseudoRegret D μ I + 2 * ρ * phiD D) ∧
    ∀ (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)) (alg : BanditAlg A), IsRewardModel κ →
      agentExp alg P κ (fun μ _ I => pseudoSwapRegret D μ I) ≤
        agentExp alg P κ (fun μ _ I => pseudoRegret D μ I) + 2 * ρ * phiD D := by
  have point (μ : Fin T → A → ℝ) (hm : ∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1)
      (hs : IsRhoSlow μ ρ) (I : Fin T → A) :
      pseudoSwapRegret D μ I ≤ pseudoRegret D μ I + 2 * ρ * phiD D := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => ∑ t, D t * μ t a)
    have hg : ((0 : ℝ) : WithTop ℝ) ≤ gap D μ a := by
      refine Finset.le_inf fun b _ => WithTop.coe_le_coe.mpr ?_
      simp only [mul_sub, Finset.sum_sub_distrib, sub_nonneg]
      rw [← ha]
      exact Finset.le_sup' (f := fun c => ∑ t, D t * μ t c) (Finset.mem_univ b)
    have hp : ∑ t, D t * psiD D t = phiD D := by
      unfold psiD phiD
      rw [Finset.sum_comm (f := fun s t => D s * D t * |(t.val : ℝ) - s.val|)]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    rw [← hp]
    refine Finset.sup'_le _ _ fun f _ => ?_
    refine le_trans ?_ (add_le_add_left (Finset.le_sup' (f := fun b =>
      ∑ t, D t * (μ t b - μ t (I t))) (Finset.mem_univ a)) _)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hle : μ t (f (I t)) ≤ μ t a + 2 * ρ * psiD D t := by
      by_cases e : a = f (I t)
      · rw [← e]
        have hd : 0 ≤ ρ * psiD D t := by
          unfold psiD
          rw [Finset.mul_sum]
          refine Finset.sum_nonneg fun s _ => ?_
          rw [mul_left_comm]
          exact mul_nonneg (hD.1 s) ((abs_nonneg _).trans (drift hs a t s))
        linarith
      · linarith [WithTop.coe_le_coe.mp (hg.trans (lemma_4_1 ρ μ hm hs D hD a _ e t))]
    linarith [mul_le_mul_of_nonneg_left hle (hD.1 t)]
  refine ⟨point, ?_⟩
  intro κ alg hκ
  let _ := hP.1
  let _ := hκ.1
  have hb := first_ae (κ := κ) hP.2
  have hi := avg_int alg measurable_snd measurable_fst hb (fun μ I => pseudoRegret D μ I)
    (fun I => by unfold pseudoRegret; exact Continuous.finset_sup'_apply _ (fun _ _ => by fun_prop))
  have hj := avg_int alg measurable_snd measurable_fst hb (fun μ I => pseudoSwapRegret D μ I)
    (fun I => by unfold pseudoSwapRegret; exact Continuous.finset_sup'_apply _ (fun _ _ => by fun_prop))
  unfold agentExp
  refine (integral_mono_ae hj (hi.add (integrable_const (2 * ρ * phiD D))) ?_).trans ?_
  · filter_upwards [hb, first_ae (κ := κ) h42] with p hm hs
    simp only [Pi.add_apply]
    calc
      _ ≤ ∑ I, seqProb alg p.2 I * (pseudoRegret D p.1 I + 2 * ρ * phiD D) :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (point _ hm hs I) (seq_nn alg _ _)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, seq_sum, one_mul]
  · simp only [Pi.add_apply]
    rw [integral_add hi (integrable_const _)]
    simp
