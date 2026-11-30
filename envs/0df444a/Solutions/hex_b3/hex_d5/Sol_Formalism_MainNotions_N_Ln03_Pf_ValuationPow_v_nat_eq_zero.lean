-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_nat_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:56.974907+00:00
-- url     : https://prove2.me/submissions/7db64632-9a72-46cd-8915-2f9dad3789ce

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_ed.hex_dc.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nat_nonneg
import Theorems.hex_b9.hex_75.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_int_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
private theorem withTop_rat_add_pos_of_nonneg_of_pos {a b : WithTop ℚ} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b :=
  lt_of_lt_of_le hb (le_add_of_nonneg_left ha)
private theorem exists_int_bezout_of_coprime (p m : ℕ) (h : Nat.Coprime p m) :
    ∃ a b : ℤ, a * (p : ℤ) + b * (m : ℤ) = 1 := by
  refine ⟨Nat.gcdA p m, Nat.gcdB p m, ?_⟩
  have h2 := Nat.gcd_eq_gcd_ab p m
  rw [Nat.Coprime.gcd_eq_one h] at h2
  push_cast at h2
  first
  | linear_combination -h2
  | linarith
  | nlinarith
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hvp : 0 < v (p : LL)) (m : ℕ) (hm : ¬ p ∣ m) :
    v (m : LL) = 0 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * (p : ℤ) + b * (m : ℤ) = 1 := by
    first
    | exact Nat.isCoprime_iff_coprime.mpr hcop
    | exact exists_int_bezout_of_coprime p m hcop
  have h1 : (a : LL) * (p : LL) + (b : LL) * (m : LL) = 1 := by
    first
    | exact_mod_cast congrArg (Int.cast : ℤ → LL) hab
    | (have h := congrArg (Int.cast : ℤ → LL) hab; push_cast at h; exact h)
  refine le_antisymm ?_ (v_nat_nonneg v m)
  by_contra hlt
  push_neg at hlt
  have hA : 0 < v ((a : LL) * (p : LL)) := by
    rw [AddValuation.map_mul]; exact withTop_rat_add_pos_of_nonneg_of_pos (v_int_nonneg v a) hvp
  have hB : 0 < v ((b : LL) * (m : LL)) := by
    rw [AddValuation.map_mul]; exact withTop_rat_add_pos_of_nonneg_of_pos (v_int_nonneg v b) hlt
  have h2 := AddValuation.map_add v ((a : LL) * (p : LL)) ((b : LL) * (m : LL))
  rw [h1, AddValuation.map_one] at h2
  exact absurd (lt_of_lt_of_le (lt_min hA hB) h2) (lt_irrefl 0)
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
