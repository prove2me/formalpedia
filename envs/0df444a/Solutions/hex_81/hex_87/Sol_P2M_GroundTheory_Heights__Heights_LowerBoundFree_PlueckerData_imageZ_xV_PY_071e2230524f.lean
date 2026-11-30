-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_imageZ_xV_PY_071e2230524f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:33.766956+00:00
-- url     : https://prove2.me/submissions/645bdc08-c932-47e8-ba37-22e51cbc1b17

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_GenericFibreKerTarget
import Definitions.hex_ec.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
import Theorems.hex_37.hex_be.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_of_Hom_injective_446c883c97ee
import Theorems.hex_a9.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_yY_rename_xV_4f834309b8f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
variable {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
theorem _root_.solution : imageZ Pl.xV Pl.PY = mCoordIdeal D.y := by
  have hinj : Function.Injective fun g : MvPolynomial K Ω =>
      rename (Sum.inl : K → K ⊕ (Ψ × Fin (D.N - 1))) (MvPolynomial.map Pl.ofΩHom g) :=
    (rename_injective _ Sum.inl_injective).comp (map_injective _ Pl.ofΩHom_injective)
  ext f
  show mConeMap Pl.yY (rename Pl.xV f) = 0 ↔ mConeMap D.y f = 0
  rw [mConeMap_yY_rename_xV]
  exact ⟨fun h => hinj (h.trans (by simp)), fun h => by simp [h]⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
