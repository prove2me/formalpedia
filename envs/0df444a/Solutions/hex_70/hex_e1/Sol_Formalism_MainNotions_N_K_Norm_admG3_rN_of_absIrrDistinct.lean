-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.admG3_rN_of_absIrrDistinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:43.711852+00:00
-- url     : https://prove2.me/submissions/2ea83c93-6515-450d-af86-15a06fbe4baf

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
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (h : TruncatedSeriesCountingIdentities.admG3 i r ρ π)
    (habs : ∀ x, AbsIrrDistinct (repK D.nd i (rN i r ρ π) x)) : TruncatedSeriesCountingIdentities.admG3 i (rN i r ρ π) ρ π := by
  obtain ⟨_, h2, h3⟩ := h
  refine ⟨habs, fun x g => ?_, h3⟩
  rw [← h2 x g]
  exact (Matrix.charpoly_map (rO D.nd i (rN i r ρ π) x g) (IsLocalRing.residue (D.nd.O i))).trans
    ((congrArg (Polynomial.map (IsLocalRing.residue (D.nd.O i))) (charpoly_rN i r ρ π hd x g)).trans
      (Matrix.charpoly_map (rO D.nd i r x g) (IsLocalRing.residue (D.nd.O i))).symm)
end Formalism.MainNotions.N.K.Norm
