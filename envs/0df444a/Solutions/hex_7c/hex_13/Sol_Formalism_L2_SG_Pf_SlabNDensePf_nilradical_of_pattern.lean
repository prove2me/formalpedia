-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.nilradical_of_pattern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:06:30.941248+00:00
-- url     : https://prove2.me/submissions/9bf955f3-0804-4296-bee4-73ce70cd6a44

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
import Theorems.hex_6d.hex_17.Thm_Formalism_L2_SG_Pf_SlabNDensePf_nf_of_pat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
attribute [local instance] starRA
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution : NfOfPat := fun _ X u x h => nf_of_pat X u x h
end Formalism.L2.SG.Pf.SlabNDensePf
