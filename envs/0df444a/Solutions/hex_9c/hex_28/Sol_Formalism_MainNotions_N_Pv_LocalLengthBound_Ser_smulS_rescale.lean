-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:48:25.198877+00:00
-- url     : https://prove2.me/submissions/fa70b684-58f6-4d85-86b4-17da1c2cbddd

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Theorems.hex_f5.hex_35.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_eq_sum
import Theorems.hex_e4.hex_50.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_resc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
private theorem exists_nat_gt_int_sub (k m : ℤ) : ∃ N : ℕ, k - m < N := by
  first
  | exact exists_nat_gt (k - m)
  | exact ⟨(k - m).toNat + 1, by omega⟩
  | exact ⟨(k - m).toNat + 1, by have := Int.self_le_toNat (k - m); omega⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
end
end

set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
theorem _root_.solution {m : ℤ} {f : ℤ → V} (hf : LB m f) (χ : LL) (hχ : χ ≠ 0)
    (g : PowerSeries LL) : smulS (PowerSeries.rescale χ g) (resc χ f) = resc χ (smulS g f) := by
  funext k
  obtain ⟨N, hN⟩ := exists_nat_gt_int_sub k m
  rw [smulS_eq_sum (LB_resc hf χ) _ k N hN]
  show _ = χ ^ k • smulS g f k
  rw [smulS_eq_sum hf g k N hN, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : χ ^ j * χ ^ (k - (j : ℤ)) = χ ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ hχ]
    congr 1
    omega
  show PowerSeries.coeff j (PowerSeries.rescale χ g) • (χ ^ (k - (j : ℤ)) • f (k - j)) =
    χ ^ k • (PowerSeries.coeff j g • f (k - j))
  rw [PowerSeries.coeff_rescale, smul_smul, smul_smul, mul_right_comm, e]
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
