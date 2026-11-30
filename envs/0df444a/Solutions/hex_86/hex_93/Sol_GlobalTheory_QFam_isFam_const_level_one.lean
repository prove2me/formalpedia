-- Prove2me | solution 1 for GlobalTheory.QFam.isFam_const_level_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:29.685313+00:00
-- url     : https://prove2.me/submissions/414ae81b-3797-4111-bede-d11638cfe3d6

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFamConstLevelOne
import Theorems.hex_d7.hex_98.Thm_GlobalTheory_QFam_isFam_const_of_isMF
import Theorems.hex_37.hex_e1.Thm_GlobalTheory_QFam_isFam_const_E4
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_QFam_isFam_const_E6
import Theorems.hex_65.hex_e6.Thm_GlobalTheory_QFam_isFam_const_DD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.QFam
namespace GlobalTheory.QFam
theorem _root_.solution (ι : Type) (act : ι → SL(2, ℤ) → ι) :
    (∀ (k : ℤ) (F : ℍ → ℂ), IsMF k F → IsFam act k fun _ => F) ∧ IsFam act 4 (fun _ => ⇑E₄) ∧
      IsFam act 6 (fun _ => ⇑E₆) ∧ IsFam act 12 fun _ => DD :=
  ⟨isFam_const_of_isMF ι act, isFam_const_E4 ι act, isFam_const_E6 ι act, isFam_const_DD ι act⟩
end GlobalTheory.QFam
