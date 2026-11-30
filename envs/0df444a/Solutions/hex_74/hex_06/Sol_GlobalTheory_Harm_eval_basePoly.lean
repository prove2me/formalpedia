-- Prove2me | solution 1 for GlobalTheory.Harm.eval_basePoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:56:57.357499+00:00
-- url     : https://prove2.me/submissions/4679ace2-d8b3-42f6-8bbf-d93b27873959

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_4c.hex_e9.Thm_GlobalTheory_Harm_eval_xForm
import Theorems.hex_eb.hex_19.Thm_GlobalTheory_Harm_eval_yForm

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
theorem _root_.solution :
    eval (fun v : Var T p q (Fin n) =>
      Sum.elim (baseCovec R h) (baseVec R h) v.2.1 v.2.2) (basePoly R h c c') = 1 := by
  simp only [basePoly, minorProd, map_prod, map_mul, map_pow]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [Finset.prod_eq_one, Finset.prod_eq_one, mul_one]
  · intro i _
    rw [yMinor, RingHom.map_det]
    refine (congrArg (fun A => det A ^ c' t i) (?_ : _ = (1 : Matrix _ _ R))).trans (by simp)
    ext a b
    simp [eval_yForm, baseVec, Pi.single_apply, Matrix.one_apply, eq_comm]
  · intro i _
    rw [xMinor, RingHom.map_det]
    refine (congrArg (fun A => det A ^ c t i) (?_ : _ = (1 : Matrix _ _ R))).trans (by simp)
    ext a b
    simp [eval_xForm, baseCovec, Pi.single_apply, Matrix.one_apply, eq_comm]
end GlobalTheory.Harm
