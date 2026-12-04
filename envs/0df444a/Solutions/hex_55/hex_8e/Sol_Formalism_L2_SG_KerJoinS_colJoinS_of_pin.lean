-- Prove2me | solution 1 for Formalism.L2.SG.KerJoinS.colJoinS_of_pin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:44:03.619681+00:00
-- url     : https://prove2.me/submissions/628fe464-27d2-459c-b916-2e3c34896618

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict Formalism.L2.SG.ProjRows
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KerJoinS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} (hF : FinX Y) (I : SIso D.s (sOf hF))
  {Fm : ∀ u, Formalism.L2.Forms.Forms0 D u} (Tr : ∀ u, Transport X u (Fm u))
namespace Formalism.L2.SG.KerJoinS
theorem _root_.solution (hIn : ∀ u, ColDictInto X (Tr u) Y.hK) (hBi : ∀ u, ColDictBij X (Tr u) Y.hK)
    (hpin : ∀ u (x : D.s.Cu u),
      (I.eCu u x : Cu X u Y.hK) = (colDict X (Tr u) Y.hK (hIn u) (hBi u)).symm (D.s_Cu u x)) :
    ColJoinS hF I Tr := by
  intro u
  refine ⟨LinearIsometryEquiv.refl ℂ _, fun ψ => ?_⟩
  have e1 := (colDict X (Tr u) Y.hK (hIn u) (hBi u)).apply_symm_apply
      ((D.s_Cu u) ((D.s_Cu u).symm ⟨(D.eMu u ψ).1, (D.eMu u ψ).2.1⟩))
  rw [(D.s_Cu u).apply_symm_apply] at e1
  have e2 := congrArg Subtype.val e1
  change colDictL X (Tr u) Y.hK
    ((I.eCu u ((D.s_Cu u).symm ⟨(D.eMu u ψ).1, (D.eMu u ψ).2.1⟩) : Cu X u Y.hK)) = _
  rw [hpin, (D.s_Cu u).apply_symm_apply]
  exact e2
end Formalism.L2.SG.KerJoinS
