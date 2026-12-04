-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.valR_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:41.737121+00:00
-- url     : https://prove2.me/submissions/dfb35eb4-3ee0-4e57-b8d8-1f35bd010e94

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Definitions.hex_cc.hex_f9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfB
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
theorem _root_.solution {M : RatModel o Ω} {H : LB M.Z} {e : H.ι → Ω} {s : H.Sec} {x : Ω} (hv : M.HasVal e s x)
    {σ : o →+* ℂ} {i : H.ι} {y : CxPts M.s σ} (hy : y ∈ ptsIn M.s σ (H.U i)) :
    valR y.1 (H.U i) (s.f i) = M.val y.1 (x / e i) := by
  have hr : Set.range y.1 ⊆ (H.U i : Set M.Z) := by
    rintro _ ⟨w, rfl⟩
    exact hy (show w ∈ (⊤ : (Sp ℂ).Opens) from trivial)
  have hne : ((H.U i : Set M.Z)).Nonempty := ⟨_, hr ⟨IsLocalRing.closedPoint ℂ, rfl⟩⟩
  exact (RatModel.val_eq hr (hv i hne)).symm
end PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
