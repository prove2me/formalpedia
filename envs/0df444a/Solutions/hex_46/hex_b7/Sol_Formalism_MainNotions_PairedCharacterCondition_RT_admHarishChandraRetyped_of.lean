-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.admHarishChandraRetyped_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:51:24.19897+00:00
-- url     : https://prove2.me/submissions/27e3b692-c7e7-4ce9-a115-4c9319aca63d

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_2d.hex_5d.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_hcBody_of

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
      TypesHC (D.host.g k)) :
    AdmHarishChandraTypes P := by
  rintro k C O ⟨T⟩
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  obtain ⟨h1, h2, h3, h4⟩ := h k C O
  exact hcBody_of T h1 h2 h3 h4
end Formalism.MainNotions.PairedCharacterCondition.RT
