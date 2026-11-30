-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_val_nat_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:16:51.697537+00:00
-- url     : https://prove2.me/submissions/7f7c0b6e-1ace-497e-9a41-be54616bba25

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_73.hex_6a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_val_nat_nonneg
import Theorems.hex_5a.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_val_int_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (s : ℕ) (hs : ¬ Pl.resChar w ∣ s) : Pl.val w (s : LL) = 0 := by
  have hp := Pl.resChar_prime w
  have hcop : Nat.Coprime (Pl.resChar w) s := (Nat.Prime.coprime_iff_not_dvd hp).mpr hs
  have hbez := Nat.gcd_eq_gcd_ab (Pl.resChar w) s
  rw [hcop.gcd_eq_one] at hbez
  have h1 : (1 : LL) = (Pl.resChar w : LL) * ((Nat.gcdA (Pl.resChar w) s : ℤ) : LL) +
      (s : LL) * ((Nat.gcdB (Pl.resChar w) s : ℤ) : LL) := by
    have := congrArg (fun z : ℤ => (z : LL)) hbez
    push_cast at this
    exact this
  have hnn := bwA_val_nat_nonneg Pl w s
  refine le_antisymm ?_ hnn
  by_contra hpos
  push_neg at hpos
  have hvp : (0 : WithTop ℤ) < Pl.val w (Pl.resChar w : LL) := by
    rw [Pl.val_resChar w]
    have := Pl.ramIdx_pos w
    first
      | exact_mod_cast this
      | exact WithTop.coe_lt_coe.mpr (by exact_mod_cast this)
  have hA := bwA_val_int_nonneg Pl w (Nat.gcdA (Pl.resChar w) s)
  have hB := bwA_val_int_nonneg Pl w (Nat.gcdB (Pl.resChar w) s)
  have h2 : (0 : WithTop ℤ) < Pl.val w ((Pl.resChar w : LL) * ((Nat.gcdA (Pl.resChar w) s : ℤ) : LL)) := by
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le hvp (le_add_of_nonneg_right hA)
  have h3 : (0 : WithTop ℤ) < Pl.val w ((s : LL) * ((Nat.gcdB (Pl.resChar w) s : ℤ) : LL)) := by
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le hpos (le_add_of_nonneg_right hB)
  have h4 := AddValuation.map_add (Pl.val w) ((Pl.resChar w : LL) * ((Nat.gcdA (Pl.resChar w) s : ℤ) : LL))
    ((s : LL) * ((Nat.gcdB (Pl.resChar w) s : ℤ) : LL))
  rw [← h1, AddValuation.map_one] at h4
  exact absurd h4 (not_le.mpr (lt_min h2 h3))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
