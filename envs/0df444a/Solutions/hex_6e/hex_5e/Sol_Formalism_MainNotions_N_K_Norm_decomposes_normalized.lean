-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.decomposes_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:54:19.486233+00:00
-- url     : https://prove2.me/submissions/afdf5090-9442-41e7-a11c-e6f64721e802

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_72.hex_0c.Thm_Formalism_MainNotions_N_K_Norm_splitMat_map
import Theorems.hex_bb.hex_74.Thm_Formalism_MainNotions_N_K_Norm_rO_rN_self
import Theorems.hex_40.hex_26.Thm_Formalism_MainNotions_N_K_Norm_eG_splitMat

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
theorem _root_.solution : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i (rN i r ρ π) ρ π := by
  refine ⟨RepresentationBoundsCohomology.eG D.R.r D.R.t (KK D.nd i), fun g u => ?_⟩
  have e1 := rO_rN_self i r ρ π g
  have e2 := splitMat_map (toK D.nd i) (rhoO D.nd i ρ π g) (chiVec D.R.t (D.nd.chi i) g)
  have hM : (mapM (toK D.nd i) (rO D.nd i (rN i r ρ π) π)) g =
      splitMat (t := D.R.t) ((rhoO D.nd i ρ π g).map (toK D.nd i))
        (fun c => toK D.nd i ((chiU D.nd i ((c : ℕ) + 1) g : (D.nd.O i)ˣ) : D.nd.O i)) :=
    (congrArg (fun A => Matrix.map A (toK D.nd i)) e1).trans e2
  rw [hM]
  exact eG_splitMat _ _ u
end Formalism.MainNotions.N.K.Norm
