-- Prove2me | solution 1 for UpperTheory.GalC.kapOf_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:28:16.466181+00:00
-- url     : https://prove2.me/submissions/4e57efc6-103a-4520-b03c-5ba5cf278d8b

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_KapSharpTr
import Theorems.hex_ed.hex_6f.Thm_UpperTheory_GalC_iiStar_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} (Λ : CutD D)
set_option maxHeartbeats 1600000
variable {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (S : RowSide D EE)
namespace UpperTheory.GalC
theorem _root_.solution {n : ℕ} (ty : Fin n → D.what₂.FT) : (sideTr Λ S).kapOf ty = S.kapOf ty := by
  unfold RowSide.kapOf RowSide.kapRatio; rw [iiStar_tr]; rfl
end UpperTheory.GalC
