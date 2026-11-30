-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.admG1_rN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:33:20.786647+00:00
-- url     : https://prove2.me/submissions/907699bf-572a-4b67-bcf3-60e8c2ca7744

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_69.hex_d2.Thm_Formalism_MainNotions_N_K_Norm_charpoly_rN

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
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (h : TruncatedSeriesCountingIdentities.admG1 i r) : TruncatedSeriesCountingIdentities.admG1 i (rN i r ρ π) := by
  intro g k
  have e : (fun x : D.nd.X i => ((rO D.nd i (rN i r ρ π) x g).charpolyRev).coeff k) =
      (fun x : D.nd.X i => ((rO D.nd i r x g).charpolyRev).coeff k) := by
    funext x
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, charpoly_rN i r ρ π hd x g]
  rw [e]
  exact h g k
end Formalism.MainNotions.N.K.Norm
