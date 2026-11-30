-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.gram_cOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:13:38.472312+00:00
-- url     : https://prove2.me/submissions/9b90b195-1348-4c1e-95c3-1bafe1d6fd05

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_8c.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (g : ι → S.V) (hG : IsUnit (gramOf g).det) (v : S.V) :
    (gramOf g) *ᵥ cOf g v = fun l => S.hT (g l) v := by
  rw [cOf_eq, Matrix.mulVec_mulVec, mul_nonsing_inv _ hG, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
