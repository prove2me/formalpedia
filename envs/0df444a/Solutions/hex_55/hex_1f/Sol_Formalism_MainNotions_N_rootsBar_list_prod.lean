-- Prove2me | solution 1 for Formalism.MainNotions.N.rootsBar_list_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:51:14.933286+00:00
-- url     : https://prove2.me/submissions/acd22c16-68c7-4561-a1fd-492006197a0a

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ad.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfJointCond
import Theorems.hex_24.hex_e9.Thm_Formalism_MainNotions_N_rootsBar_mul
import Theorems.hex_f5.hex_65.Thm_Formalism_MainNotions_N_rootsBar_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution {g : ℕ} [Fact g.Prime] (l : List (ZMod g)[X]) (h : ∀ a ∈ l, a ≠ 0) :
    Formalism.CyclotomicNorms.rootsBar l.prod = (l.map Formalism.CyclotomicNorms.rootsBar).sum := by
  induction l with
  | nil => exact rootsBar_one
  | cons a l ih =>
    have hl : ∀ b ∈ l, b ≠ 0 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      rootsBar_mul a l.prod (h a List.mem_cons_self) (List.prod_ne_zero (fun h0 => hl 0 h0 rfl)), ih hl]
end Formalism.MainNotions.N
