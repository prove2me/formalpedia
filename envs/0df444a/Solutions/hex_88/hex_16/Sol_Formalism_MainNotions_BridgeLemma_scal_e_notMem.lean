-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.scal_e_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:19.047101+00:00
-- url     : https://prove2.me/submissions/870d11e6-6914-425b-9af1-82d5efb85877

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Theorems.hex_af.hex_6a.Thm_Formalism_MainNotions_BridgeLemma_geo_coefX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (a : Fin r) : F.e a ∉ F.Xa a.val := by
  intro h
  have h1 := geo_coefX F a 1 0 (Submodule.zero_mem _)
  have h2 := geo_coefX F a 0 (F.e a) h
  rw [one_smul, add_zero] at h1
  rw [zero_smul, zero_add] at h2
  rw [h1] at h2
  exact one_ne_zero h2
end Formalism.MainNotions.BridgeLemma
