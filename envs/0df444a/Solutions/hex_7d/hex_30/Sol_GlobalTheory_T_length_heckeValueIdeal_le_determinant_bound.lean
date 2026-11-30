-- Prove2me | solution 1 for GlobalTheory.T.length_heckeValueIdeal_le_determinant_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:45:44.422137+00:00
-- url     : https://prove2.me/submissions/66e373ac-7934-4c48-8a12-757312f64bec

import Mathlib
import Definitions.hex_16.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeValueIdealLeDeterminantBound
import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_c2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeValueIdealLeDeterminantBoundStatement
import Theorems.hex_e2.hex_94.Thm_GlobalTheory_BlockDetPoly_main
import Theorems.hex_3d.hex_96.Thm_GlobalTheory_BlockDet_main
import Theorems.hex_9e.hex_8c.Thm_GlobalTheory_CutDetOrd_main
import Theorems.hex_9f.hex_7a.Thm_GlobalTheory_CutDet_main
import Theorems.hex_35.hex_ba.Thm_GlobalTheory_Cut_ResidualSelmer_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → Formalism.MainNotions.IdempotentChoiceDepthZero.IsOrthogonalIdempotentDecomposition D.nd r ρ π S → π ∈ Xs → π ∈ D.nd.Z i → NoChiOff i r Xs → Module.length (D.nd.O i) (D.nd.O i ⧸ ccOff i Xs π) ≤ Module.length (D.nd.O i) ↥(cocRho i r S Xs) + ∑ c : Fin D.R.t, Module.length (D.nd.O i) ↥(cocChi i r S Xs c) := by
  first | exact @GlobalTheory.CutDetOrd.main | exact GlobalTheory.CutDetOrd.main | (intros; apply GlobalTheory.CutDetOrd.main <;> assumption)
end _root_.GlobalTheory.T
