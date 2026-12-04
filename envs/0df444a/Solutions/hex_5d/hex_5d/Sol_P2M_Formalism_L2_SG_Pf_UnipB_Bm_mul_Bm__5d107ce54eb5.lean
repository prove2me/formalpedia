-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_UnipB_Bm_mul_Bm__5d107ce54eb5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:32:22.678164+00:00
-- url     : https://prove2.me/submissions/43c09d2c-d036-449d-9b26-c0f46e278c96

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Theorems.hex_b3.hex_35.Thm_Formalism_L2_SG_Pf_UnipB_cE_recon
import Theorems.hex_ac.hex_8b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bm__mulVec_ecb3dccfd1b1
import Theorems.hex_07.hex_e9.Thm_Formalism_L2_SG_Pf_UnipB_Bm_mulVec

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
theorem _root_.solution : Bm X * Bm' X = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Bm'_mulVec, Bm_mulVec, cE_recon, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.UnipB
