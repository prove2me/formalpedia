-- Prove2me | solution 1 for GlobalTheory.T.length_cutCoboundaryModule_le_unitDelta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:15:01.129553+00:00
-- url     : https://prove2.me/submissions/d304f335-c045-4425-83ef-82af87dadccd

import Mathlib
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCutCoboundaryModuleLeUnitDelta
import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCutCoboundaryModuleLeUnitDeltaStatement
import Theorems.hex_be.hex_b0.Thm_GlobalTheory_Cut_CobOrd_main
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_Cut_Cob_main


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
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → Formalism.MainNotions.IdempotentChoiceDepthZero.IsOrthogonalIdempotentDecomposition D.nd r ρ π S → π ∈ Xs → lenCob i (WpO D.nd i ρ π) (cocRho i r S Xs) ≤ ((2 * D.R.r : ℕ) : ℕ∞) * lenQ i (del51 D.nd S S.π') ∧ ∀ c : Fin D.R.t, lenCob i (chiRatO D.nd i ((c : ℕ) + 1)) (cocChi i r S Xs c) ≤ 2 * lenQ i (del51 D.nd S S.π') := by
  first | exact @GlobalTheory.Cut.CobOrd.main | exact GlobalTheory.Cut.CobOrd.main | (intros; apply GlobalTheory.Cut.CobOrd.main <;> assumption)
end _root_.GlobalTheory.T
