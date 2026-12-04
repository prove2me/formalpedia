-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.host2_TNorm_and_cls_splitK_of_prime_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:05:26.026479+00:00
-- url     : https://prove2.me/submissions/a04ded92-19e7-4f82-90d8-24f2af02c9a4

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_29.hex_c9.Thm_Formalism_MainNotions_Inhab_twoPrimeField_split_of_modEq
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_88.hex_5e.Thm_Formalism_MainNotions_Inhab_tnorm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : R.A) (ex : Finset ℕ) {T : ℕ} (hp : T.Prime) {u v : ℤ}
    (hT : (T : ℤ) = (1 + (B.MT : ℕ) * u) ^ 2 + B.d * ((B.MT : ℕ) * v) ^ 2) :
    TNorm (host2 B u0 ex) T ∧ (host2 B u0 ex).cls T = .splitK :=
  ⟨tnorm_of (host2 B u0 ex) u v T B.MT hT rfl,
    (twoPrimeField_split_of_modEq B u0 ex hp ((form_mod hT).of_mul_right _)).1⟩
end Formalism.MainNotions.Inhab
