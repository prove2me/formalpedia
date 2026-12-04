-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.adelicHermitian_hyperbolicE_anisotropic_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:44:43.620417+00:00
-- url     : https://prove2.me/submissions/8df9b7a6-cf0a-4e4b-aacb-03af1e0472e9

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
import Theorems.hex_a0.hex_fc.Thm_Formalism_L2_SG_Pf_SlabNDensePf_hA_incl
import Theorems.hex_b0.hex_d8.Thm_Formalism_L2_SG_Pf_UnipB_hE_ez
import Theorems.hex_fc.hex_09.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_incl
import Theorems.hex_e7.hex_b7.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_incl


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
theorem _root_.solution (a : Fin D.R.rS) : hA X.B.I (incl X.B.I (X.eR a)) (incl X.B.I (X.zR u)) = 0 := by
  rw [hA_incl, hE_ez X u a, map_zero]
end Formalism.L2.SG.Pf.SlabNDensePf
