-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.admHC_of_GL_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:26.008136+00:00
-- url     : https://prove2.me/submissions/0f507f58-5804-43e0-9c4c-13fd4a2562a1

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_46.hex_b7.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_admHarishChandraRetyped_of
import Theorems.hex_3a.hex_a0.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_admHC_of_tied_labels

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
open Formalism.IrreducibleCountingLemmas.TYPES
variable {D : D7}
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution (P : Pend D)
    (h : ∀ k : Fin 2, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      TypesHC (D.host.g k))
    (hT : LzCompatibility P) : HarishChandraLabels P := admHC_of_tied_labels P hT (admHarishChandraRetyped_of P h)
end Formalism.MainNotions.PairedCharacterCondition.RT
