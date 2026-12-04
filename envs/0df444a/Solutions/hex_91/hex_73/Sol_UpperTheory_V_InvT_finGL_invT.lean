-- Prove2me | solution 1 for UpperTheory.V.InvT.finGL_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:38.43899+00:00
-- url     : https://prove2.me/submissions/bc2771ff-da29-4759-9cda-c1413d133094

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_24.hex_ad.Thm_UpperTheory_V_InvT_cornerGL_invT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace UpperTheory.V.InvT
theorem _root_.solution (k : GL (Fin a) (Af E)) : finGL E a (invT a (Af E) k) = invT a (Ad E) (finGL E a k) :=
  cornerGL_invT _ k
end UpperTheory.V.InvT
