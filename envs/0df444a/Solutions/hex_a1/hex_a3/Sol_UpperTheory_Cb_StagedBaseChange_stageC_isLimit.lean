-- Prove2me | solution 1 for UpperTheory.Cb.StagedBaseChange.stageC_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:47:02.441145+00:00
-- url     : https://prove2.me/submissions/b7ac95d4-70f5-4f80-80cf-6c05531ee256

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
import Theorems.hex_b3.hex_b5.Thm_UpperTheory_Cb_StagedBaseChange_idx_directed
import Theorems.hex_e9.hex_32.Thm_UpperTheory_Cb_StagedBaseChange_baseC_isLimit
import Theorems.hex_34.hex_ef.Thm_LateralTheory_E_LeafInclDescendPf_bcLift_isPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf LateralTheory.E.LeafInclPiecePf
open UpperTheory UpperTheory.Cb UpperTheory.Cb.StagedBaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
namespace UpperTheory.Cb.StagedBaseChange
theorem _root_.solution {R R1 : Subalgebra k Ω} (h1 : R ≤ R1) (hR1 : R1.FG) {Y D : Scheme.{0}} {g : Y ⟶ Sp Ω}
    {q : D ⟶ Sp R} {v : Y ⟶ D} (hp : IsPullback v g q (toR R)) : Nonempty (IsLimit (stageC h1 hp.w)) := by
  haveI := idx_directed R1
  haveI : Nonempty (Idx R1) := ⟨⟨R1, le_rfl, hR1⟩⟩
  haveI : IsFiltered (Idx R1) := inferInstance
  haveI : IsCofiltered (Idx R1)ᵒᵖ := inferInstance
  haveI : IsConnected (Idx R1)ᵒᵖ := IsCofiltered.isConnected _
  obtain ⟨hc⟩ := baseC_isLimit R1 hR1
  refine ⟨isLimitOfIsPullbackOfIsConnected (stageP h1 q) _ (baseC R1) ⟨g, ?_⟩ ?_ hc⟩
  · intro S
    exact (pullback.lift_snd _ _ _).symm
  · intro S
    exact bcLift_isPullback _ hp
end UpperTheory.Cb.StagedBaseChange
