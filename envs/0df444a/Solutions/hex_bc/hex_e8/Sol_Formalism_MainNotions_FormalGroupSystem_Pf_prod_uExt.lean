-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.prod_uExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:11.278002+00:00
-- url     : https://prove2.me/submissions/c6b6be72-a1e4-4781-9764-2256fb21d995

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Theorems.hex_64.hex_12.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_uExt_eq
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (u : ℕ → X.G.Kf) {j : ℕ} (hj : j ≤ X.mm) :
    ∏ a ∈ Icc 1 j, uExt X u a = ∏ a ∈ Icc 1 j, u a :=
  Finset.prod_congr rfl fun a ha => uExt_eq X u (by rw [Finset.mem_Icc] at ha ⊢; omega)
end Formalism.MainNotions.FormalGroupSystem.Pf
