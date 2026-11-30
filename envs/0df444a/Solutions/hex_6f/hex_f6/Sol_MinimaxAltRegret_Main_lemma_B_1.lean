-- Prove2me | solution 1 for MinimaxAltRegret.Main.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:24.387113+00:00
-- url     : https://prove2.me/submissions/c4efcc2c-f886-46d6-9e9f-ea4f62aa85a7

import Theorems.hex_e6.hex_3a.Thm_MinimaxAltRegret_Main_alternatingRegret_integrable_of_continuous
import Theorems.hex_36.hex_3f.Thm_MinimaxAltRegret_Main_disk_losses_properties
import Theorems.hex_7a.hex_1f.Thm_MinimaxAltRegret_Main_bernoulli_product_weights
import Theorems.hex_a3.hex_93.Thm_MinimaxAltRegret_Main_disk_epoch_expected_play
import Theorems.hex_30.hex_a5.Thm_MinimaxAltRegret_Main_disk_epoch_expected_cost
import Theorems.hex_51.hex_a3.Thm_MinimaxAltRegret_Main_disk_epoch_gap_numeric
import Theorems.hex_d2.hex_18.Thm_MinimaxAltRegret_Main_disk_reference_drift
import Theorems.hex_5d.hex_e0.Thm_MinimaxAltRegret_Main_disk_epoch_count
import Theorems.hex_c6.hex_82.Thm_MinimaxAltRegret_Main_disk_regret_epoch_decomposition

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace E2Sketch
open MinimaxAltRegret.Main

lemma diskDelta_pos (k : ℕ) : 0 < diskDelta k := by
  unfold diskDelta diskScale; positivity

lemma diskBitProb_mem (J t : ℕ) : 0 ≤ diskBitProb J t ∧ diskBitProb J t ≤ 1 := by
  unfold diskBitProb
  split_ifs
  · have h := diskDelta_pos (diskEpochOf t)
    unfold diskProb
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]; linarith
  · exact ⟨le_refl _, zero_le_one⟩

lemma unitDisk_convex : Convex ℝ unitDisk := by
  have : unitDisk = Metric.closedBall (0 : Point 2) 1 := by
    ext x; simp [unitDisk, Metric.mem_closedBall, dist_zero_right]
  rw [this]; exact convex_closedBall _ _

lemma diskDir_mem (φ : ℝ) : diskDir φ ∈ unitDisk := by
  have h : ‖diskDir φ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [diskDir, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  simp [unitDisk, h]

lemma diskLoss_props (J : ℕ) (β : ℕ → Bool) (t : ℕ) :
    Continuous (diskLoss J β t) ∧ ConvexOn ℝ unitDisk (diskLoss J β t) ∧
      ∀ x ∈ unitDisk, diskLoss J β t x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold diskLoss
  split_ifs with h1 h2
  · obtain ⟨-, -, -, a, b, c⟩ := disk_losses_properties (diskPhase β (diskEpochOf t))
      (diskDelta (diskEpochOf t)) (diskDelta_pos _)
    exact ⟨a, b, c⟩
  · obtain ⟨a, b, c, -, -, -⟩ := disk_losses_properties (diskPhase β (diskEpochOf t))
      (diskDelta (diskEpochOf t)) (diskDelta_pos _)
    exact ⟨a, b, c⟩
  · refine ⟨continuous_const, convexOn_const 0 unitDisk_convex, fun x _ => ?_⟩
    simp

end E2Sketch

open MinimaxAltRegret.Main E2Sketch in
theorem solution :
    0 < diskConstant ∧ ∀ T : ℕ, 5 ≤ T →
      ∃ (N : ℕ) (env : FiniteEnvironment (Point 2 → ℝ) N), 0 < N ∧
        (∀ j, continuousLosses01 unitDisk T (env.sequence j)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (learner : HistoryLearner unitDisk (Point 2 → ℝ) Ω),
          (∀ j, Integrable (fun ω => alternatingRegret unitDisk T (env.sequence j)
            (fun t => (response learner (env.sequence j) t ω).val)) μ) ∧
          diskConstant*Real.log (T : ℝ) ≤
            ∑ j, env.weight j * ∫ ω, alternatingRegret unitDisk T (env.sequence j)
              (fun t => (response learner (env.sequence j) t ω).val) ∂μ := by
  refine ⟨?_, ?_⟩
  · unfold diskConstant
    have : 0 < Real.log 65536 := Real.log_pos (by norm_num)
    positivity
  intro T hT
  set J := diskEpochs T with hJdef
  obtain ⟨hJT, hcount⟩ := disk_epoch_count T hT
  obtain ⟨hw0, hw1, -⟩ := bernoulli_product_weights T (fun t => diskBitProb J t)
    (fun t => diskBitProb_mem J t)
  have hW : ∀ b, diskWeight J T b = ∏ t, (if b t then diskBitProb J t else 1 - diskBitProb J t) :=
    fun b => rfl
  have hw0' : ∀ b, 0 ≤ diskWeight J T b := fun b => by rw [hW]; exact hw0 b
  have hw1' : ∑ b, diskWeight J T b = 1 := by simp only [hW]; exact hw1
  set e := Fintype.equivFin (Fin T → Bool)
  let env : FiniteEnvironment (Point 2 → ℝ) (Fintype.card (Fin T → Bool)) :=
    { weight := fun j => diskWeight J T (e.symm j)
      nonnegative := fun j => hw0' _
      mass_one := by
        rw [Equiv.sum_comp e.symm (fun b => diskWeight J T b)]; exact hw1'
      sequence := fun j => diskLoss J (diskBits T (e.symm j)) }
  refine ⟨Fintype.card (Fin T → Bool), env, Fintype.card_pos, ?_, ?_⟩
  · intro j t _
    obtain ⟨a, b, c⟩ := diskLoss_props J (diskBits T (e.symm j)) t
    exact ⟨a.continuousOn, b, c⟩
  intro Ω _ μ _ learner
  -- actions under outcome vector b
  let xs : (Fin T → Bool) → ℕ → Ω → unitDisk := fun b t ω =>
    response learner (diskLoss J (diskBits T b)) t ω
  have hxs : ∀ b t, Measurable (xs b t) := fun b t => learner.measurable_choose t _
  have hbound : ∀ b, ∀ t < T, ∀ a ∈ unitDisk, |diskLoss J (diskBits T b) t a| ≤ 1 := by
    intro b t _ a ha
    obtain ⟨-, -, c⟩ := diskLoss_props J (diskBits T b) t
    have := c a ha
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hK1 : ∀ b, Integrable (fun ω => alternatingRegret unitDisk T (diskLoss J (diskBits T b))
        (fun t => (xs b t ω).val)) μ ∧
      ∀ ω, comparatorRegret T (diskLoss J (diskBits T b)) (fun t => (xs b t ω).val)
          (diskDir (diskPhase (diskBits T b) J)) ≤
        alternatingRegret unitDisk T (diskLoss J (diskBits T b)) (fun t => (xs b t ω).val) :=
    fun b => alternatingRegret_integrable_of_continuous μ unitDisk T _ (xs b) (hxs b)
      (fun t _ => (diskLoss_props J _ t).1) 1 (hbound b) _ (diskDir_mem _)
  -- integrability of single loss terms
  have hterm : ∀ b s t, Integrable (fun ω => diskLoss J (diskBits T b) s (xs b t ω).val) μ := by
    intro b s t
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall ?_)
    · exact ((diskLoss_props J _ s).1.measurable.comp
        (measurable_subtype_coe.comp (hxs b t))).aestronglyMeasurable
    · intro ω
      obtain ⟨-, -, c⟩ := diskLoss_props J (diskBits T b) s
      have := c _ (xs b t ω).2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hplay : ∀ b k, Integrable (fun ω => diskEpochPlay J (diskBits T b) k
      (fun t => (xs b t ω).val)) μ := by
    intro b k
    unfold diskEpochPlay
    exact integrable_finsetSum _ (fun i _ => (hterm b _ _).add (hterm b _ _))
  refine ⟨fun j => (hK1 (e.symm j)).1, ?_⟩
  -- rewrite the environment average as a sum over outcome vectors
  have hsum : (∑ j, env.weight j * ∫ ω, alternatingRegret unitDisk T (env.sequence j)
      (fun t => (response learner (env.sequence j) t ω).val) ∂μ) =
      ∑ b, diskWeight J T b * ∫ ω, alternatingRegret unitDisk T (diskLoss J (diskBits T b))
        (fun t => (xs b t ω).val) ∂μ :=
    Equiv.sum_comp e.symm (fun b => diskWeight J T b * ∫ ω, alternatingRegret unitDisk T
      (diskLoss J (diskBits T b)) (fun t => (xs b t ω).val) ∂μ)
  rw [hsum]
  -- pathwise lower bound by the epoch decomposition at v_J
  have hlow : ∀ b, (∑ k ∈ Finset.range J,
      ((∫ ω, diskEpochPlay J (diskBits T b) k (fun t => (xs b t ω).val) ∂μ) -
        diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J)))) ≤
      ∫ ω, alternatingRegret unitDisk T (diskLoss J (diskBits T b))
        (fun t => (xs b t ω).val) ∂μ := by
    intro b
    have hdec : ∀ ω, comparatorRegret T (diskLoss J (diskBits T b)) (fun t => (xs b t ω).val)
        (diskDir (diskPhase (diskBits T b) J)) =
        ∑ k ∈ Finset.range J, (diskEpochPlay J (diskBits T b) k (fun t => (xs b t ω).val) -
          diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J))) := fun ω =>
      disk_regret_epoch_decomposition T J hJT _ _ _
    have hint : Integrable (fun ω => ∑ k ∈ Finset.range J,
        (diskEpochPlay J (diskBits T b) k (fun t => (xs b t ω).val) -
          diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J)))) μ :=
      integrable_finsetSum _ (fun k _ => (hplay b k).sub (integrable_const _))
    calc (∑ k ∈ Finset.range J,
          ((∫ ω, diskEpochPlay J (diskBits T b) k (fun t => (xs b t ω).val) ∂μ) -
            diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J))))
        = ∫ ω, ∑ k ∈ Finset.range J,
            (diskEpochPlay J (diskBits T b) k (fun t => (xs b t ω).val) -
              diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J))) ∂μ := by
          symm
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [integral_sub (hplay b k) (integrable_const _), integral_const]
            simp
          · intro k _; exact (hplay b k).sub (integrable_const _)
      _ ≤ _ := by
          refine integral_mono hint (hK1 b).1 (fun ω => ?_)
          rw [← hdec ω]; exact (hK1 b).2 ω
  calc diskConstant * Real.log (T : ℝ) ≤ (J : ℝ) / 80 := hcount
    _ = ∑ k ∈ Finset.range J, (1 / 20 - 3 / 80 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ k ∈ Finset.range J,
        ((∑ b, diskWeight J T b * ∫ ω, diskEpochPlay J (diskBits T b) k
            (fun t => (xs b t ω).val) ∂μ) -
          ∑ b, diskWeight J T b *
            diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J))) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hkJ : k < J := Finset.mem_range.mp hk
        have hP := disk_epoch_expected_play T J hJT k hkJ Ω μ learner
        have hC := disk_epoch_expected_cost T J hJT k hkJ
        have hG := disk_epoch_gap_numeric k
        have hD : (∑ b, diskWeight J T b *
            diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J))) ≤
            (∑ b, diskWeight J T b * diskEpochCost J (diskBits T b) k
              (diskDir (diskPhase (diskBits T b) (k+1)))) + 3 / 80 := by
          calc _ ≤ ∑ b, diskWeight J T b * (diskEpochCost J (diskBits T b) k
                (diskDir (diskPhase (diskBits T b) (k+1))) + 3 / 80) :=
                Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
                  (disk_reference_drift J _ k hkJ) (hw0' b))
            _ = _ := by
                simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1', one_mul]
        have hxsP : (∑ b, diskWeight J T b * ∫ ω, diskEpochPlay J (diskBits T b) k
            (fun t => (xs b t ω).val) ∂μ) = ∑ b : Fin T → Bool, diskWeight J T b *
              ∫ ω, diskEpochPlay J (diskBits T b) k
                (fun t => (response learner (diskLoss J (diskBits T b)) t ω).val) ∂μ := rfl
        rw [hxsP]
        linarith
    _ = ∑ b, diskWeight J T b * ∑ k ∈ Finset.range J,
          ((∫ ω, diskEpochPlay J (diskBits T b) k (fun t => (xs b t ω).val) ∂μ) -
            diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) J))) := by
        simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range J)]
    _ ≤ _ := Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hlow b) (hw0' b))
