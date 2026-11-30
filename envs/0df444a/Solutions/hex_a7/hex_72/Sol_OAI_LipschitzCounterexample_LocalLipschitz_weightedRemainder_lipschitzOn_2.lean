-- Prove2me | solution 2 for OAI.LipschitzCounterexample.LocalLipschitz.weightedRemainder_lipschitzOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T21:32:15.52688+00:00
-- url     : https://prove2.me/submissions/8cab5962-a234-4ea6-b613-debdc9683579

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/CompactLipschitz.lean:L124-L157
-- (upload_full_project.md Phase 4): solution for node OAI.LipschitzCounterexample.LocalLipschitz.weightedRemainder_lipschitzOn. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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

-- ---- from OAI.Analysis.LipschitzEquivalence.CompactLipschitz ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

universe uM uI

noncomputable section
open scoped BigOperators InnerProductSpace Topology ENNReal
open scoped Topology ENNReal NNReal
open scoped Classical ENNReal NNReal InnerProductSpace Topology
open Filter Set
open scoped NNReal Topology
open Filter Set

namespace LipschitzCounterexample.LocalLipschitz
variable {M : Type uM} {I : Type uI} [MetricSpace M] [Fintype I]

end LipschitzCounterexample.LocalLipschitz

namespace LipschitzCounterexample.LocalLipschitz
variable {M : Type uM} {I : Type uI} [MetricSpace M] [Fintype I]

omit [MetricSpace M] in
theorem weightedRemainder_sub (d : M → ℝ) (z : I → M) (φ : I → M → ℝ) (x y : M) :
    weightedRemainder d z φ x-weightedRemainder d z φ y =
      (1-∑ j,φ j x)*(d x-d y)+∑ j,(φ j x-φ j y)*(d (z j)-d y) := by
  simp only [weightedRemainder, sub_mul, mul_sub, one_mul, Finset.sum_sub_distrib,
    Finset.sum_mul]
  have h₁ : ∑ j, d x * φ j x = ∑ j, φ j x * d x := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have h₂ : ∑ j, d y * φ j y = ∑ j, φ j y * d y := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have h₃ : ∑ j, d (z j) * φ j x = ∑ j, φ j x * d (z j) := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have h₄ : ∑ j, d (z j) * φ j y = ∑ j, φ j y * d (z j) := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [h₁,h₂,h₃,h₄]
  ring

theorem weightedRemainder_lipschitzOn (d : M → ℝ) (z : I → M) (φ : I → M → ℝ)
    {K O : Set M} {A B ε : ℝ≥0}
    (hd : LipschitzOnWith A d O) (hφ : ∀ j, LipschitzWith B (φ j))
    (hsum : ∀ x, (∑ j,φ j x) ∈ Icc (0 : ℝ) 1)
    (hsmall : ∀ x ∈ K, |d x| ≤ ε) (hzsmall : ∀ j, |d (z j)| ≤ ε) :
    LipschitzOnWith (A+2*Fintype.card I*B*ε) (weightedRemainder d z φ) (K ∩ O) := by
  classical
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,weightedRemainder_sub]
  have hxφ : |1-∑ j,φ j x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hsum x).2)]
    linarith [(hsum x).1]
  have hfirst : |(1-∑ j,φ j x)*(d x-d y)| ≤ (A : ℝ)*dist x y := by
    rw [abs_mul]
    calc
      _ ≤ 1*|d x-d y| := mul_le_mul_of_nonneg_right hxφ (abs_nonneg _)
      _ ≤ (A : ℝ)*dist x y := by simpa only [one_mul,Real.dist_eq] using hd.dist_le_mul x hx.2 y hy.2
  have hterm (j : I) : |(φ j x-φ j y)*(d (z j)-d y)| ≤
      (B : ℝ)*dist x y*(2*(ε : ℝ)) := by
    rw [abs_mul]
    have hl := (hφ j).dist_le_mul x y
    rw [Real.dist_eq] at hl
    exact mul_le_mul hl ((abs_sub _ _).trans (by linarith [hzsmall j,hsmall y hy.1]))
      (abs_nonneg _) (by positivity)
  have hsecond : |∑ j,(φ j x-φ j y)*(d (z j)-d y)| ≤
      (Fintype.card I : ℝ)*((B : ℝ)*dist x y*(2*(ε : ℝ))) := by
    calc
      _ ≤ ∑ j,|(φ j x-φ j y)*(d (z j)-d y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I, (B : ℝ)*dist x y*(2*(ε : ℝ)) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = _ := by simp
  refine (abs_add_le _ _).trans ?_
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
  nlinarith
end LipschitzCounterexample.LocalLipschitz

namespace LipschitzCounterexample.LocalGeometry
variable {M : Type uM} {I : Type uI} [MetricSpace M] [Fintype I]

end LipschitzCounterexample.LocalGeometry

end

end OAI

-- ---- platform node ----
open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.LocalLipschitz
open scoped BigOperators InnerProductSpace Topology ENNReal
open scoped Topology ENNReal NNReal
open scoped Classical ENNReal NNReal InnerProductSpace Topology
open Filter Set
open scoped NNReal Topology
open Filter Set


theorem solution.{uM,uI} : type_of% @_root_.OAI.LipschitzCounterexample.LocalLipschitz.weightedRemainder_lipschitzOn.{uM,uI} := @_root_.OAI.LipschitzCounterexample.LocalLipschitz.weightedRemainder_lipschitzOn.{uM,uI}
