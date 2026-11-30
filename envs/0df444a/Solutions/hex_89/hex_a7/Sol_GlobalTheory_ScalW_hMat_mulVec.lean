-- Prove2me | solution 1 for GlobalTheory.ScalW.hMat_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:21:14.329204+00:00
-- url     : https://prove2.me/submissions/1c17dd50-d58e-4251-85ad-13058e27eade

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_02.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalWIdent
import Theorems.hex_ac.hex_9c.Thm_GlobalTheory_ScalW_prjM_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ScalW
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.ScalW
theorem _root_.solution (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (y : VA X.B.I) :
    hMat X u c *ᵥ y = c • y + (1 - c) • prj X u y := by
  rw [hMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, prjM_mulVec]
end GlobalTheory.ScalW
