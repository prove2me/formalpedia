-- Prove2me | solution 1 for OAI.LipschitzCounterexample.LocalLipschitz.weightedRemainder_lipschitzOn
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T20:26:48.726962+00:00
-- url     : https://prove2.me/submissions/0bc92c0a-c524-43f7-8aa7-b8397dde7197

import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Definitions.hex_f9.hex_5c.Def_OAI_Analysis_LipschitzEquivalence_SeparableCoordinates
import Definitions.hex_cc.hex_7f.Def_OAI_Analysis_LipschitzEquivalence_LocalLipschitz
import Definitions.hex_c7.hex_18.Def_OAI_Analysis_LipschitzEquivalence_CompactLipschitz

open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.LocalLipschitz
universe uM uI
open scoped BigOperators InnerProductSpace Topology ENNReal
open scoped Topology ENNReal NNReal
open scoped Classical ENNReal NNReal InnerProductSpace Topology
open Filter Set
open scoped NNReal Topology
open Filter Set
variable {M : Type uM} {I : Type uI} [MetricSpace M] [Fintype I]


theorem solution (d : M → ℝ) (z : I → M) (φ : I → M → ℝ)
    {K O : Set M} {A B ε : ℝ≥0}
    (hd : LipschitzOnWith A d O) (hφ : ∀ j, LipschitzWith B (φ j))
    (hsum : ∀ x, (∑ j,φ j x) ∈ Icc (0 : ℝ) 1)
    (hsmall : ∀ x ∈ K, |d x| ≤ ε) (hzsmall : ∀ j, |d (z j)| ≤ ε) :
    LipschitzOnWith (A+2*Fintype.card I*B*ε) (weightedRemainder d z φ) (K ∩ O) := by
  classical
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  set S : M → ℝ := fun x => ∑ j, φ j x with hS
  have hW : ∀ w, weightedRemainder d z φ w = d w * (1 - S w) + ∑ j, d (z j) * φ j w := by
    intro w
    simp only [weightedRemainder, hS, sub_mul, Finset.sum_sub_distrib]
    rw [mul_sub, Finset.mul_sum]
    ring
  have hφd : ∀ j, |φ j x - φ j y| ≤ B * dist x y := by
    intro j; have := (hφ j).dist_le_mul x y; rwa [Real.dist_eq] at this
  have hdd : |d x - d y| ≤ A * dist x y := by
    have := hd.dist_le_mul x hx.2 y hy.2; rwa [Real.dist_eq] at this
  have hSd : |S y - S x| ≤ Fintype.card I * (B * dist x y) := by
    simp only [hS, ← Finset.sum_sub_distrib]
    calc |∑ j, (φ j y - φ j x)| ≤ ∑ j, |φ j y - φ j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I, (B * dist x y : ℝ) := Finset.sum_le_sum (fun j _ => by rw [abs_sub_comm]; exact hφd j)
      _ = _ := by simp
  have h3 : |∑ j, d (z j) * φ j x - ∑ j, d (z j) * φ j y| ≤ Fintype.card I * (ε * (B * dist x y)) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j, (d (z j) * φ j x - d (z j) * φ j y)| ≤ ∑ j, |d (z j) * φ j x - d (z j) * φ j y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I, (ε * (B * dist x y) : ℝ) := Finset.sum_le_sum (fun j _ => by
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (hzsmall j) (hφd j) (abs_nonneg _) ε.coe_nonneg)
      _ = _ := by simp
  have hSx := hsum x
  have h1 : |(d x - d y) * (1 - S x)| ≤ A * dist x y := by
    rw [abs_mul]
    have : |1 - S x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hSx.1, hSx.2]
    calc |d x - d y| * |1 - S x| ≤ (A * dist x y) * 1 := mul_le_mul hdd this (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : |d y * (S y - S x)| ≤ ε * (Fintype.card I * (B * dist x y)) := by
    rw [abs_mul]; exact mul_le_mul (hsmall y hy.1) hSd (abs_nonneg _) ε.coe_nonneg
  rw [Real.dist_eq, hW, hW]
  have e : d x * (1 - S x) + ∑ j, d (z j) * φ j x - (d y * (1 - S y) + ∑ j, d (z j) * φ j y) =
      (d x - d y) * (1 - S x) + d y * (S y - S x) + (∑ j, d (z j) * φ j x - ∑ j, d (z j) * φ j y) := by ring
  rw [e]
  calc _ ≤ |(d x - d y) * (1 - S x)| + |d y * (S y - S x)| + |∑ j, d (z j) * φ j x - ∑ j, d (z j) * φ j y| :=
        abs_add_three _ _ _
    _ ≤ A * dist x y + ε * (Fintype.card I * (B * dist x y)) + Fintype.card I * (ε * (B * dist x y)) := by
        linarith
    _ = ((A + 2 * Fintype.card I * B * ε : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

