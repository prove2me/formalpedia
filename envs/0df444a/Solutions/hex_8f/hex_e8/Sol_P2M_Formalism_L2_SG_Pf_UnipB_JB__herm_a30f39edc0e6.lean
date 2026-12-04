-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_UnipB_JB__herm_a30f39edc0e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:17:51.033981+00:00
-- url     : https://prove2.me/submissions/b5f0b550-bbe1-4dc1-b6bc-933644f03943

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Theorems.hex_c7.hex_4f.Thm_Formalism_L2_SG_Pf_UnipB_JB_herm
import Theorems.hex_9b.hex_e3.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__eq_inv_4320913ef577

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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution : (JB' X)ᴴ = JB' X := by
  rw [JB'_eq_inv, Matrix.conjTranspose_nonsing_inv, JB_herm]
end Formalism.L2.SG.Pf.UnipB
