-- Prove2me | solution 1 for ProperEqExtensive.Sec4.ustar_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:01:41.507688+00:00
-- url     : https://prove2.me/submissions/e12d4828-424a-407c-9eb2-2739112b113c

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained
import Theorems.hex_dd.hex_c5.Thm_ProperEqExtensive_Sec21_seqPoly_bounds

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ip_sub_le (T : TFDP) (u v x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    ip u x - ip v x ≤ ∑ k, |u k - v k| := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 := ((Sec21.seqPoly_bounds T x hx).1 k).1
  have h1 := ((Sec21.seqPoly_bounds T x hx).1 k).2
  have : u k * x k - v k * x k = (u k - v k) * x k := by ring
  rw [this]
  calc (u k - v k) * x k ≤ |u k - v k| * x k :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |u k - v k| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |u k - v k| := mul_one _

theorem ustar_le_add (T : TFDP) (u v : Fin T.m → ℝ) (σ : Fin T.m) :
    T.ustar u σ ≤ T.ustar v σ + ∑ k, |u k - v k| := by
  obtain ⟨xu, hxu, hxuσ, hxuv, -⟩ := ustar_attained T u σ
  obtain ⟨xv, hxv, hxvσ, hxvv, hmaxv⟩ := ustar_attained T v σ
  have h1 := ip_sub_le T u v xu hxu
  have h2 := hmaxv xu hxu hxuσ
  linarith

theorem ustar_lipschitz' (T : TFDP) (u v : Fin T.m → ℝ) (σ : Fin T.m) :
    |T.ustar u σ - T.ustar v σ| ≤ ∑ k, |u k - v k| := by
  rw [abs_le]
  have h1 := ustar_le_add T u v σ
  have h2 := ustar_le_add T v u σ
  have h3 : ∑ k, |v k - u k| = ∑ k, |u k - v k| :=
    Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
  constructor <;> linarith

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (T : TFDP) (u v : Fin T.m → ℝ) (σ : Fin T.m) :
    |T.ustar u σ - T.ustar v σ| ≤ ∑ k, |u k - v k| :=
  ProperEqExtensive.Sec4.ustar_lipschitz' T u v σ
