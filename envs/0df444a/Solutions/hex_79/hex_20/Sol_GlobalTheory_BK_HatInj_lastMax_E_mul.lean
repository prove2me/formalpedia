-- Prove2me | solution 1 for GlobalTheory.BK.HatInj.lastMax_E_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:05.896911+00:00
-- url     : https://prove2.me/submissions/1053c047-3b2e-4197-a0bc-f73adce50aee

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
import Theorems.hex_77.hex_76.Thm_GlobalTheory_BK_rad_pos
import Theorems.hex_97.hex_80.Thm_GlobalTheory_BK_rad_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open GlobalTheory.BK PowerSeries Filter Topology
namespace GlobalTheory.BK.HatInj
private theorem coeff_E_mul' {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ)
    (h : K⟦X⟧) (n : ℕ) :
    coeff n (E K l e * h) = (if e ≤ n then coeff (n - e) h else 0) + (l : K) * coeff n h := by
  rw [E, add_mul, map_add, coeff_X_pow_mul', ← map_natCast (C : K →+* K⟦X⟧) l, coeff_C_mul]
variable {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ) [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e]
end GlobalTheory.BK.HatInj
namespace GlobalTheory.BK
end GlobalTheory.BK
end

set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj
variable {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ) [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e]
namespace GlobalTheory.BK.HatInj
theorem _root_.solution {h : K⟦X⟧} {d : ℕ}
    (H : LastMax (fun n => ‖coeff n h‖ * rad l (1 / e) ^ n) d) :
    LastMax (fun n => ‖coeff n (E K l e * h)‖ * rad l (1 / e) ^ n) (d + e) := by
  have hr : 0 < rad l (1 / (e : ℝ)) := rad_pos l _
  have hre : rad l (1 / (e : ℝ)) ^ e = ‖(l : K)‖ := rad_pow l e
  have hl : 0 < ‖(l : K)‖ := norm_pos_iff.mpr (l_ne_zero (K := K) l)
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hlow : ∀ n, n < e → ‖coeff n (E K l e * h)‖ * rad l (1 / (e : ℝ)) ^ n =
      ‖(l : K)‖ * (‖coeff n h‖ * rad l (1 / (e : ℝ)) ^ n) := by
    intro n hn
    rw [coeff_E_mul', if_neg (not_le.mpr hn), zero_add, norm_mul]
    ring
  have hhigh : ∀ k, ‖coeff (k + e) (E K l e * h)‖ * rad l (1 / (e : ℝ)) ^ (k + e) ≤
      max (‖(l : K)‖ * (‖coeff k h‖ * rad l (1 / (e : ℝ)) ^ k))
        (‖(l : K)‖ * (‖coeff (k + e) h‖ * rad l (1 / (e : ℝ)) ^ (k + e))) := by
    intro k
    rw [coeff_E_mul', if_pos (Nat.le_add_left e k), Nat.add_sub_cancel]
    calc ‖coeff k h + (l : K) * coeff (k + e) h‖ * rad l (1 / (e : ℝ)) ^ (k + e)
        ≤ max ‖coeff k h‖ ‖(l : K) * coeff (k + e) h‖ * rad l (1 / (e : ℝ)) ^ (k + e) :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr.le _)
      _ = _ := by
          rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _)]
          congr 1
          · rw [pow_add, hre]; ring
          · rw [norm_mul]; ring
  have htop : ‖coeff (d + e) (E K l e * h)‖ * rad l (1 / (e : ℝ)) ^ (d + e) =
      ‖(l : K)‖ * (‖coeff d h‖ * rad l (1 / (e : ℝ)) ^ d) := by
    rw [coeff_E_mul', if_pos (Nat.le_add_left e d), Nat.add_sub_cancel]
    have hsmall : ‖(l : K) * coeff (d + e) h‖ < ‖coeff d h‖ := by
      have hlt := mul_lt_mul_of_pos_left (H.2 (d + e) (by omega)) hl
      refine lt_of_mul_lt_mul_right ?_ (pow_pos hr (d + e)).le
      calc ‖(l : K) * coeff (d + e) h‖ * rad l (1 / (e : ℝ)) ^ (d + e)
          = ‖(l : K)‖ * (‖coeff (d + e) h‖ * rad l (1 / (e : ℝ)) ^ (d + e)) := by
            rw [norm_mul]; ring
        _ < ‖(l : K)‖ * (‖coeff d h‖ * rad l (1 / (e : ℝ)) ^ d) := hlt
        _ = ‖coeff d h‖ * rad l (1 / (e : ℝ)) ^ (d + e) := by rw [pow_add, hre]; ring
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne', max_eq_left hsmall.le,
      pow_add, hre]
    ring
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · show ‖coeff n (E K l e * h)‖ * rad l (1 / (e : ℝ)) ^ n ≤ ‖coeff (d + e) (E K l e * h)‖ * rad l (1 / (e : ℝ)) ^ (d + e)
    rw [htop]
    rcases lt_or_ge n e with hne | hne
    · rw [hlow n hne]
      exact mul_le_mul_of_nonneg_left (H.1 n) hl.le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hne
      exact (hhigh k).trans (max_le (mul_le_mul_of_nonneg_left (H.1 k) hl.le)
        (mul_le_mul_of_nonneg_left (H.1 (k + e)) hl.le))
  · show ‖coeff n (E K l e * h)‖ * rad l (1 / (e : ℝ)) ^ n < ‖coeff (d + e) (E K l e * h)‖ * rad l (1 / (e : ℝ)) ^ (d + e)
    rw [htop]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show e ≤ n by omega)
    exact (hhigh k).trans_lt (max_lt (mul_lt_mul_of_pos_left (H.2 k (by omega)) hl)
      (mul_lt_mul_of_pos_left (H.2 (k + e) (by omega)) hl))
end GlobalTheory.BK.HatInj
