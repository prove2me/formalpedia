-- Prove2me | solution 1 for UpperTheory.KStar.nu_pos_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:47.565394+00:00
-- url     : https://prove2.me/submissions/ad4f174a-a03f-4b52-987f-42202b40adae

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_fc.hex_1c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuBasic
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_TotientLeOfCycPowEqOne
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Theorems.hex_35.hex_2e.Thm_UpperTheory_KStar_exists_cycZ_pow_ne_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0c.hex_41.Thm_KStar_Tree_nuOf_pos_of_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
open UpperTheory UpperTheory.KStar
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw)
namespace UpperTheory.KStar
theorem _root_.solution (K : Type) [CommRing K] [Nontrivial K] [Algebra (X.O0 i) K]
    (h : ∀ g : GE N, algebraMap (X.O0 i) K ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) ^ (D.R.t * D.R.r) = 1) : 0 < nu X i := by
  exact _root_.KStar.Tree.nuOf_pos_of_res (X.l i) (cycZ D.host.E N.Om (X.l i)) (D.R.t * D.R.r) (exists_cycZ_pow_ne_one X i)
    ((algebraMap (X.O0 i) K).comp (algebraMap ℤ_[X.l i] (X.O0 i))) h
end UpperTheory.KStar
