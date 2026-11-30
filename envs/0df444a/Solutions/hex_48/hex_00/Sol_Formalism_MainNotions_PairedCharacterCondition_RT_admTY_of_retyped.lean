-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.admTY_of_retyped
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:45:00.167926+00:00
-- url     : https://prove2.me/submissions/885b7363-86b2-49a3-90b2-304f6af1ee47

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_3c.hex_db.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_lpCancel_of
import Theorems.hex_a2.hex_f4.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_admTY_iff_and_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution (hLP : LPMs N A) (h : AdmTypeTheory N A) : MonodromyInertiaType N A := (admTY_iff_and_cancel N A).2 ⟨h hLP, lpCancel_of N A hLP⟩
end Formalism.MainNotions.PairedCharacterCondition.RT
