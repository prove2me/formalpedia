-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.eq_zero_of_valuation_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:19.437036+00:00
-- url     : https://prove2.me/submissions/5bbd2814-035e-4205-9322-e5c6af093067

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_98.hex_95.Thm_P2M_GroundTheory_FunctionField_Place_valuation_algebraMap__1215bcdcaa8c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (v : Place k K) {f : ℕ} {s : Fin f → K}
    (hs1 : ∀ α, v.valuation (s α) ≤ 1)
    (hs : ∀ d : Fin f → k, v.valuation (∑ α, algebraMap k K (d α) * s α) < 1 → d = 0)
    {π : K} (hπ0 : π ≠ 0) (hπ : v.valuation π < 1) :
    ∀ (e : ℕ) (d : Fin e → Fin f → k),
      v.valuation (∑ a, ∑ α, algebraMap k K (d a α) * (π ^ (a : ℕ) * s α)) ≤
        v.valuation π ^ e → d = 0 := by
  intro e
  induction e with
  | zero => intro d _; funext a; exact a.elim0
  | succ e ih =>
    intro d hd
    rw [Fin.sum_univ_succ] at hd
    set T := ∑ a : Fin e, ∑ α, algebraMap k K (d a.succ α) * (π ^ (a : ℕ) * s α) with hT
    have hsplit : ∑ a : Fin e, ∑ α, algebraMap k K (d a.succ α) * (π ^ ((a.succ : Fin (e + 1)) : ℕ) * s α)
        = π * T := by
      rw [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hsplit] at hd
    have hT1 : v.valuation T ≤ 1 := by
      refine Valuation.map_sum_le _ fun a _ => Valuation.map_sum_le _ fun α _ => ?_
      rw [map_mul, map_mul, map_pow]
      refine mul_le_one' ?_ (mul_le_one' (pow_le_one' hπ.le _) (hs1 α))
      by_cases hd0 : d a.succ α = 0
      · rw [hd0, map_zero, map_zero]; exact zero_le
      · rw [v.valuation_algebraMap' hd0]
    have hπT : v.valuation (π * T) ≤ v.valuation π := by
      rw [map_mul]; exact mul_le_of_le_one_right' hT1
    have h0 : d 0 = 0 := by
      apply hs
      have hsum0 : (∑ α, algebraMap k K (d 0 α) * s α) =
          (∑ α, algebraMap k K (d 0 α) * (π ^ ((0 : Fin (e + 1)) : ℕ) * s α) + π * T) - π * T := by
        simp
      rw [hsum0]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (lt_of_le_of_lt hπT hπ))
      refine lt_of_le_of_lt hd ?_
      rw [pow_succ]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hπ.le _)) hπ
    have hTle : v.valuation T ≤ v.valuation π ^ e := by
      have hd' : v.valuation (π * T) ≤ v.valuation π ^ e * v.valuation π := by
        rw [← pow_succ]
        simpa [h0] using hd
      rw [map_mul, mul_comm] at hd'
      exact le_of_mul_le_mul_right hd' (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ0))
    have hrest := ih (fun a => d a.succ) hTle
    funext a
    refine Fin.cases h0 (fun b => ?_) a
    exact congrFun hrest b
end GroundTheory.FunctionField.Place
