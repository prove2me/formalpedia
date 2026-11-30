-- Prove2me | solution 1 for GlobalTheory.LvT.admissibleBasis_of_naturalComparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:14:43.524634+00:00
-- url     : https://prove2.me/submissions/957c65f4-492b-4930-99dd-4c51f3e49926

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
namespace GlobalTheory.LvT
theorem _root_.solution (cl : letI := D.host.cmStar; ∀ i, X.C.cls i → Submodule (𝓞 D.host.E) (D.sp.X i).V)
    (hcl : letI := D.host.cmStar; ∀ i c, Submodule.IsLattice D.host.E (cl i c))
    (O : Formalism.MainNotions.GL3Theta.LiftObj D X.C) (h : NatComp X cl O) : admB X cl O.mt O.dt := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  refine ⟨hcl, O.c13, π, h1, h2, h3, fun i hi => ?_⟩
  obtain ⟨co, a, b, c⟩ := h4 i hi
  exact ⟨co, O.L0 i, a, b, fun d => ⟨O.lat i d, c d, O.dt_lat i d⟩⟩
end GlobalTheory.LvT
