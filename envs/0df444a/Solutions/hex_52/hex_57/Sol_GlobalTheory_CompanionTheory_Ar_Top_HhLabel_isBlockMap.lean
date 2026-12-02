-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhLabel.isBlockMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:21.067154+00:00
-- url     : https://prove2.me/submissions/f7783d83-5faf-40ae-9c52-205b99e71cdd

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
import Definitions.hex_07.hex_7f.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsWord
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_2b.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightLabelInvariant
import Theorems.hex_26.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhLabel_blockMap_bijective
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhLabel_coordMap_injective
import Theorems.hex_52.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhLabel_coordMap_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (FlBlock FlIdx PFl xLine xDeg yFl fsHerm ΩFl refNorm)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhLabel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.HhLabel
theorem _root_.solution (σ : Equiv.Perm Ψ) : IsBlockMap (blockMap (N := N) σ) (coordMap σ) :=
  ⟨(blockMap_bijective σ).1, coordMap_injective σ, fun _ => rfl, fun q _ => coordMap_surjective σ q⟩
end GlobalTheory.CompanionTheory.Ar.Top.HhLabel
