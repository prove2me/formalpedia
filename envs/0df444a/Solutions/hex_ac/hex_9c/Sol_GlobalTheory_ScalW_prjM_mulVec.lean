-- Prove2me | solution 1 for GlobalTheory.ScalW.prjM_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:50.248163+00:00
-- url     : https://prove2.me/submissions/9218b8ba-25bc-42bc-b603-e3b526c7deed

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_02.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalWIdent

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
theorem _root_.solution (y : VA X.B.I) : prjM X u *ᵥ y = prj X u y := by
  rw [prjM, LinearMap.toMatrix'_mulVec]; rfl
end GlobalTheory.ScalW
