-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lift_substitution_column_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:43:21.80149+00:00
-- url     : https://prove2.me/submissions/18386abc-1923-4d00-b1af-f80c055e1cab

import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
import Theorems.hex_84.hex_5b.Thm_Formalism_MainNotions_LemmaBAlt_lift_substitution_letter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_KKc_eq
import Theorems.hex_c4.hex_09.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (w : O) (LL : LiftLetters (Fin N)) (g g' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f))
    (hg : IsGLW g) (hg' : IsGLW g') (z : ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ)
    (J : Finset (Fin (r + K))) :
    liftSubst p f O w r LL g' (KKc p f (O := O) LL g z mu c J) =
      MvPolynomial.map (algebraMap O (KK O)) (ZZ p (zetaL p f w LL g g') LL.pos mu c N z J) := by
  rw [KKc_eq]
  have h1 := ZZ_map (liftSubst p f O w r LL g').toRingHom p (letG p f (O := O) LL g) LL.pos mu c N le_rfl z J
  have h2 := ZZ_map (MvPolynomial.map (algebraMap O (KK O))) p (zetaL p f w LL g g') LL.pos mu c N le_rfl z J
  rw [h2]
  refine h1.trans ?_
  congr 1
  funext i b
  exact lift_substitution_letter p f w LL g g' hg hg' i b
end Formalism.MainNotions.LemmaBAlt
