-- Prove2me | solution 1 for GlobalTheory.HermNbr.smul_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:38.616149+00:00
-- url     : https://prove2.me/submissions/f64fa766-3c0e-4bcd-99e4-67eb709e64d8

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfNotDvd
import Theorems.hex_a6.hex_8f.Thm_GlobalTheory_HermNbr_alg_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) :
    Function.Injective (fun x : Fin r → K => ϖ • x) := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, Algebra.smul_def] at this
  exact mul_left_cancel₀ (alg_ne_zero hϖ) this
end GlobalTheory.HermNbr
