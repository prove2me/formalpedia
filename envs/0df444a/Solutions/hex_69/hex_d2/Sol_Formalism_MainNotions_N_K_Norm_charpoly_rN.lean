-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.charpoly_rN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:15.755171+00:00
-- url     : https://prove2.me/submissions/b9319d6c-1c80-4f3c-aefc-8298c52912c3

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_01.hex_cc.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_charpoly_eq
import Theorems.hex_5b.hex_33.Thm_Formalism_MainNotions_N_K_Norm_conjK
import Theorems.hex_91.hex_68.Thm_Formalism_MainNotions_N_K_Norm_toK_inj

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
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (x : D.nd.X i) (g : GE D.nd) :
    (rO D.nd i (rN i r ρ π) x g).charpoly = (rO D.nd i r x g).charpoly := by
  apply Polynomial.map_injective _ (toK_inj i)
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  exact (conjK i r ρ π hd x).charpoly_eq g
end Formalism.MainNotions.N.K.Norm
