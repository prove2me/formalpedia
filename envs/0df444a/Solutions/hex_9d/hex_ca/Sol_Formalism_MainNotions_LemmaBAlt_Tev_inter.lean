-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.Tev_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:28:06.303808+00:00
-- url     : https://prove2.me/submissions/256c27c0-8be5-4b4b-be4d-e63b3e30794b

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
import Theorems.hex_24.hex_d7.Thm_Formalism_MainNotions_LemmaBAlt_glOpsE_mul
import Theorems.hex_b7.hex_ef.Thm_Formalism_MainNotions_LemmaBAlt_glOpsE_C
import Theorems.hex_2a.hex_31.Thm_Formalism_MainNotions_LemmaBAlt_Tev_C
import Theorems.hex_d4.hex_13.Thm_Formalism_MainNotions_LemmaBAlt_Tev_gen
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (e : Fin m → Fin k) (dcd : Fin k → Option (Fin m))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (hd1 : ∀ a, dcd (e a) = some a) (hd2 : ∀ c a, dcd c = some a → c = e a) (S : Set (Fin N))
    (y : Fin N × Fin k → F) (a b : Fin m) (f : MvPolynomial (Fin N × Fin k) F) :
    Tev dcd y (glOpsE F LL S e a b f) = glOpsE F LL S (id : Fin m → Fin m) a b (Tev dcd y f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [glOpsE_C, map_zero, Tev_C, glOpsE_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v ih =>
    rw [glOpsE_mul, map_add, map_mul, map_mul, map_mul, glOpsE_mul, ih, Tev_gen LL e dcd hd1 hd2]
end Formalism.MainNotions.LemmaBAlt
