-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.normAt_rN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:50:44.945779+00:00
-- url     : https://prove2.me/submissions/22765523-cda3-4d5d-8c48-e41d660984ac

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_5f.hex_89.Thm_Formalism_MainNotions_N_K_Norm_splitMat_castAdd
import Theorems.hex_d2.hex_d8.Thm_Formalism_MainNotions_N_K_Norm_splitMat_natAdd
import Theorems.hex_9a.hex_bf.Thm_Formalism_MainNotions_N_K_Norm_splitMat_off
import Theorems.hex_bb.hex_74.Thm_Formalism_MainNotions_N_K_Norm_rO_rN_self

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
theorem _root_.solution : RepresentationBoundsCohomology.NormAt D.nd (rN i r ρ π) ρ π := by
  refine ⟨fun g a b h => ?_, fun g c => ?_, fun g a b => ?_⟩
  · rw [rO_rN_self]
    exact splitMat_off _ _ a b h
  · rw [rO_rN_self]
    exact splitMat_natAdd _ _ c
  · rw [rO_rN_self]
    exact splitMat_castAdd _ _ a b
end Formalism.MainNotions.N.K.Norm
