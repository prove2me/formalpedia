-- Prove2me | solution 1 for PriorAgnosticIC.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:56:36.412485+00:00
-- url     : https://prove2.me/submissions/98a7dace-d645-40fb-a204-fc2ff2d9c6f7

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
import Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
import Definitions.hex_b4.hex_a2.Def_PriorAgnosticIC_dTV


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

private lemma changeD [Nonempty A] (D E : Fin T → ℝ) (u : Fin T → A → ℝ)
    (hu : ∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1) (I : Fin T → A) :
    extRegret E u I ≤ extRegret D u I + ∑ t, |D t - E t| := by
  refine Finset.sup'_le _ _ fun a _ => ?_
  refine le_trans ?_ (add_le_add_left (Finset.le_sup' (f := fun b =>
    ∑ t, D t * (u t b - u t (I t))) (Finset.mem_univ a)) _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have hx : |u t a - u t (I t)| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [(hu t a).1, (hu t a).2, (hu t (I t)).1, (hu t (I t)).2])
  have h := mul_le_mul_of_nonneg_left hx (abs_nonneg (E t - D t))
  rw [← abs_mul, mul_one, abs_sub_comm (E t)] at h
  linarith [le_trans (le_abs_self _) h]

theorem solution {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {T : ℕ} (D₁ D₂ : Fin T → ℝ)
    (h₁ : IsTemporalBelief D₁) (h₂ : IsTemporalBelief D₂) :
    (∀ (u : Fin T → A → ℝ), (∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1) → ∀ I : Fin T → A,
      |extRegret D₂ u I - extRegret D₁ u I| ≤ 2 * dTV D₁ D₂) ∧
    (∀ Q : Measure ((Fin T → A → ℝ) × (Fin T → A)), IsProbabilityMeasure Q →
      (∀ᵐ p ∂Q, ∀ t a, p.1 t a ∈ Set.Icc (0 : ℝ) 1) →
      |∫ p, extRegret D₂ p.1 p.2 ∂Q - ∫ p, extRegret D₁ p.1 p.2 ∂Q| ≤ 2 * dTV D₁ D₂) ∧
    (∀ (alg : BanditAlg A) (u : Fin T → A → ℝ), (∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1) →
      |expExtRegret alg D₂ u - expExtRegret alg D₁ u| ≤ 2 * dTV D₁ D₂) := by
  classical
  have point (u : Fin T → A → ℝ) (hu : ∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1) (I : Fin T → A) :
      |extRegret D₂ u I - extRegret D₁ u I| ≤ 2 * dTV D₁ D₂ := by
    have e := changeD D₂ D₁ u hu I
    simp_rw [abs_sub_comm (D₂ _)] at e
    unfold dTV
    exact abs_le.mpr ⟨by linarith, by linarith [changeD D₁ D₂ u hu I]⟩
  refine ⟨point, ?_, ?_⟩
  · intro Q hQ hu
    have hint (D : Fin T → ℝ) (hD : IsTemporalBelief D) :
        Integrable (fun p => extRegret D p.1 p.2) Q := by
      apply Integrable.of_bound (C := 1)
      · apply Measurable.aestronglyMeasurable
        apply measurable_from_prod_countable_left
        intro I
        apply Continuous.measurable
        unfold extRegret
        exact Continuous.finset_sup'_apply _ (fun a _ => by dsimp; fun_prop)
      · filter_upwards [hu] with p hp
        rw [Real.norm_eq_abs]
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun a => ∑ t, D t * (p.1 t a - p.1 t (p.2 t)))
        unfold extRegret
        rw [ha]
        refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans hD.2.le)
        intro t ht
        rw [abs_mul, abs_of_nonneg (hD.1 t)]
        exact mul_le_of_le_one_right (hD.1 t) (abs_le.mpr (by
          constructor <;> linarith [(hp t a).1, (hp t a).2, (hp t (p.2 t)).1, (hp t (p.2 t)).2]))
    rw [← integral_sub (hint D₂ h₂) (hint D₁ h₁)]
    refine (abs_integral_le_integral_abs).trans ?_
    exact (integral_mono_ae ((hint D₂ h₂).sub (hint D₁ h₁)).abs (integrable_const _)
      (hu.mono fun p hp => point _ hp p.2)).trans (by simp)
  · intro alg u hu
    unfold expExtRegret
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ I, seqProb alg u I * (2 * dTV D₁ D₂) := by
        refine Finset.sum_le_sum fun I _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (seq_nn alg u I)]
        exact mul_le_mul_of_nonneg_left (point _ hu I) (seq_nn alg u I)
      _ = _ := by rw [← Finset.sum_mul, seq_sum, one_mul]
