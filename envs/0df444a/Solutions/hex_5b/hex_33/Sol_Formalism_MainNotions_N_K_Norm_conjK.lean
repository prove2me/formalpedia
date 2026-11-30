-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.conjK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:58:02.320453+00:00
-- url     : https://prove2.me/submissions/a24e9f22-764c-45dc-affc-d32076288fef

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_f9.hex_65.Thm_Formalism_MainNotions_N_K_Norm_rO_rN_ne
import Theorems.hex_2b.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_conjK_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (x : D.nd.X i) :
    IsConjM (fun g => (rO D.nd i r x g).map (toK D.nd i))
      (fun g => (rO D.nd i (rN i r ρ π) x g).map (toK D.nd i)) := by
  by_cases hx : x = π
  · subst hx
    exact conjK_self i r ρ x hd
  · rw [rO_rN_ne i r ρ π hx]
    exact IsConjM.refl _
end Formalism.MainNotions.N.K.Norm
