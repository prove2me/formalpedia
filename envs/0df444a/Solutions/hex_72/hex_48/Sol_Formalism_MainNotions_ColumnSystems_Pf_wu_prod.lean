-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wu_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:16:59.660665+00:00
-- url     : https://prove2.me/submissions/8250c026-97a3-4fe3-98f5-64cc7e7e38ff

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Theorems.hex_d1.hex_33.Thm_Formalism_MainNotions_ColumnSystems_Pf_wuLam_val
import Theorems.hex_2f.hex_d4.Thm_Formalism_MainNotions_ColumnSystems_Pf_sdXi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {r : ℕ} (lam : Fin r → ℤ) :
    ∏ i, (sdXi r ((wuLL lam).deg i) : ℚ) = ∏ l, (sdXi r (lam l).natAbs : ℚ) := by
  show ∏ i : Fin (2 * r + 1), (sdXi r (wuDeg lam i.val) : ℚ) = _
  rw [Fin.prod_univ_eq_prod_range (fun a => (sdXi r (wuDeg lam a) : ℚ)) (2 * r + 1), Finset.prod_range_succ, two_mul,
    Finset.prod_range_add]
  have e1 : ∀ x ∈ Finset.range r, (sdXi r (wuDeg lam x) : ℚ) = (sdXi r (wuLam lam x).toNat : ℚ) := fun x hx => by
    have := Finset.mem_range.mp hx
    unfold wuDeg
    rw [if_pos this]
  have e2 : ∀ x ∈ Finset.range r, (sdXi r (wuDeg lam (r + x)) : ℚ) =
      (fun y => (sdXi r (-(wuLam lam y)).toNat : ℚ)) (r - 1 - x) := fun x hx => by
    have := Finset.mem_range.mp hx
    unfold wuDeg
    rw [if_neg (by omega), if_pos (by omega)]
    have e : 2 * r - 1 - (r + x) = r - 1 - x := by omega
    rw [e]
  have e3 : wuDeg lam (r + r) = 0 := by
    unfold wuDeg
    rw [if_neg (by omega), if_neg (by omega)]
  rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2,
    Finset.prod_range_reflect (fun y => (sdXi r (-(wuLam lam y)).toNat : ℚ)) r, e3, sdXi_zero, Nat.cast_one, mul_one,
    ← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range
      (fun x => (sdXi r (wuLam lam x).toNat : ℚ) * (sdXi r (-(wuLam lam x)).toNat : ℚ)) r]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [wuLam_val]
  rcases le_total 0 (lam l) with h | h
  · have a1 : (-(lam l)).toNat = 0 := by omega
    have a2 : (lam l).toNat = (lam l).natAbs := by omega
    rw [a1, a2, sdXi_zero, Nat.cast_one, mul_one]
  · have a1 : (lam l).toNat = 0 := by omega
    have a2 : (-(lam l)).toNat = (lam l).natAbs := by omega
    rw [a1, a2, sdXi_zero, Nat.cast_one, one_mul]
end Formalism.MainNotions.ColumnSystems.Pf
