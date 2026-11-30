-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:08.491207+00:00
-- url     : https://prove2.me/submissions/711ee00e-2868-4779-a1f9-6299ea40d5e9

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Theorems.hex_f5.hex_35.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_eq_sum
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
private theorem smulS_C_eq_smul_of_LB {m : ℤ} {f : ℤ → V} (hf : LB m f) (c : LL) :
    smulS (PowerSeries.C c) f = c • f := by
  funext k
  obtain ⟨N, hN⟩ := exists_nat_gt_int_sub k m
  rw [smulS_eq_sum hf _ k (N + 1) (by omega), Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_C, hj]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
end
end

set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
theorem _root_.solution {m : ℤ} {f : ℤ → V} (hf : LB m f) : smulS (1 : PowerSeries LL) f = f := by
  first
  | simpa using smulS_C_eq_smul_of_LB hf (1 : LL)
  | (have h1 := smulS_C_eq_smul_of_LB hf (1 : LL); rwa [map_one, one_smul] at h1)
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
