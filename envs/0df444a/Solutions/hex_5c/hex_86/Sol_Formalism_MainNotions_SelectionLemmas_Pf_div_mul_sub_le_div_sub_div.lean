-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.div_mul_sub_le_div_sub_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:48:58.295428+00:00
-- url     : https://prove2.me/submissions/02c20ce9-0359-4595-a3b6-88c12790b018

import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (n s P Q ee kk rr : ℕ) (hP : 0 < P) (hQ : 0 < Q) (hs : s < kk * P) (he : ee < rr * Q) :
    ((n / (P * Q) : ℕ) : ℤ) - ((kk + rr + 1 : ℕ) : ℤ) ≤ ((((n - s) / P - ee) / Q : ℕ) : ℤ) := by
  have hA : ((n / (P * Q) : ℕ) : ℤ) * ((P : ℤ) * Q) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (P * Q)
  have hU : (((n - s : ℕ)) : ℤ) < (((n - s) / P : ℕ) : ℤ) * P + P := by exact_mod_cast Nat.lt_div_mul_add hP
  have hW : ((((n - s) / P - ee : ℕ)) : ℤ) < ((((n - s) / P - ee) / Q : ℕ) : ℤ) * Q + Q := by
    exact_mod_cast Nat.lt_div_mul_add hQ
  have hns : (n : ℤ) - s ≤ ((n - s : ℕ) : ℤ) := by omega
  have hue : (((n - s) / P : ℕ) : ℤ) - ee ≤ ((((n - s) / P - ee : ℕ)) : ℤ) := by omega
  have hs' : (s : ℤ) < kk * P := by exact_mod_cast hs
  have he' : (ee : ℤ) < rr * Q := by exact_mod_cast he
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have hQ' : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
  set A : ℤ := ((n / (P * Q) : ℕ) : ℤ)
  set U : ℤ := (((n - s) / P : ℕ) : ℤ)
  set W : ℤ := ((((n - s) / P - ee) / Q : ℕ) : ℤ)
  have st1 : A * Q - kk < U + 1 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_left hc hP'.le
    nlinarith
  have st2 : A - rr - kk < W + 1 := by
    by_contra hc
    push_neg at hc
    have h1 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℤ) ≤ Q)
    have hk0 : (0 : ℤ) ≤ kk := by positivity
    have h2 := mul_le_mul_of_nonneg_left hQ' hk0
    nlinarith
  push_cast
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf
