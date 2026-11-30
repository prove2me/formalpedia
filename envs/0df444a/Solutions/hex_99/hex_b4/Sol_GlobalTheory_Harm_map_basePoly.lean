-- Prove2me | solution 1 for GlobalTheory.Harm.map_basePoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:22.887111+00:00
-- url     : https://prove2.me/submissions/6d5b06cb-1fd7-49c4-a66f-7d656b8afaa9

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_11.hex_88.Thm_GlobalTheory_Harm_map_minorProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype T]
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution (f : R →+* S) : MvPolynomial.map f (basePoly R h c c') = basePoly S h c c' := by
  rw [basePoly, map_minorProd, basePoly]
  congr 1
  · ext t a k; simp [baseCovec, Pi.single_apply, apply_ite f]
  · ext t a k; simp [baseVec, Pi.single_apply, apply_ite f]
end GlobalTheory.Harm
