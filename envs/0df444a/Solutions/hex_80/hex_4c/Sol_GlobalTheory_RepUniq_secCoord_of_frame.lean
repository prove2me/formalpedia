-- Prove2me | solution 1 for GlobalTheory.RepUniq.secCoord_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:46.896208+00:00
-- url     : https://prove2.me/submissions/e702554b-4c70-41a9-af78-6cea1de8674d

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_c6.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_pull_cocycle
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.RepUniq
open TopologicalSpace GlobalTheory.Cartier GlobalTheory.ProjSpace
variable {σ : Type} {T T' X X' X'' : Scheme.{0}}
variable {M : LB X} {th : σ → M.Sec} {M' : LB X'} {th' : σ → M'.Sec} {M'' : LB X''} {th'' : σ → M''.Sec}
  {x : T ⟶ X} {x' : T ⟶ X'} {x'' : T ⟶ X''}
variable {A : Type} [CommRing A]
namespace GlobalTheory.RepUniq
theorem _root_.solution (hM : M.IsLB) {x : Sp A ⟶ X} {v : σ → A} (H : Frame M th x ⊤ (fn v)) :
    SecCoord M th x v := by
  obtain ⟨j, hj, u, ⟨u, rfl⟩, e⟩ := H
  have hle : ∀ k : PUnit → M.ι, (M.pull x).U k ≤ x ⁻¹ᵁ (M.U (k ⟨⟩) ⊓ M.U j) := fun k =>
    le_inf (pull_U M x k).le (le_top.trans hj)
  refine ⟨⟨fun k => res (hle k) (pullU x _ (M.g (k ⟨⟩) j)) * res le_top u⟩, fun k l => ?_, fun i k h => ?_⟩
  · change res inf_le_left (res (hle k) (pullU x _ (M.g (k ⟨⟩) j)) * res le_top u) =
      (M.pull x).g k l * res inf_le_right (res (hle l) (pullU x _ (M.g (l ⟨⟩) j)) * res le_top u)
    rw [pull_g M x k l, map_mul, map_mul, LB.res_res, LB.res_res, LB.res_res, LB.res_res]
    exact (congrArg (· * _) (LB.pull_cocycle hM x _ _ _ _ _ _).symm).trans (mul_assoc _ _ _)
  · have e₁ := congrArg (resG _ (le_top : (M.pull x).U k ≤ ⊤)) (e i)
    rw [map_mul, resG_appLE] at e₁
    refine (appLE_compat _ x (k ⟨⟩) j h (le_top.trans hj)).trans ?_
    rw [e₁, ← mul_assoc, mul_comm]
    rfl
end GlobalTheory.RepUniq
