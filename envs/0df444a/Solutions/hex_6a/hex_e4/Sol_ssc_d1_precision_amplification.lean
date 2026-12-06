-- Prove2me | solution 1 for ssc_d1_precision_amplification
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:38.810945+00:00
-- url     : https://prove2.me/submissions/97dbb89b-660a-4195-a459-c64cbe706dac

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity


theorem solution (C : ℕ) :
    ∃ L₀ : ℕ, ∀ L u : ℕ, L₀≤L → L^4≤u^5 →
      1024*(C+1)^2*(L+1)^4 ≤ 2^u := by
  let K := 16384*(C+1)^2
  have kp : (0:ℝ)<K := by dsimp [K]; positivity
  have growth := isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 5 (by norm_num : (1:ℝ)<2)
  have eventual := growth.def (one_div_pos.mpr kp)
  obtain ⟨u₀,hu⟩ := Filter.eventually_atTop.mp eventual
  refine ⟨(u₀+1)^5,?_⟩
  intro L u large fifth
  have Lpos : 0<L := lt_of_lt_of_le (by positivity) large
  have Lpow : L≤L^4 := Nat.le_self_pow (by decide) _
  have ub : u₀+1≤u := (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp ((large.trans Lpow).trans fifth)
  have grown := hu u (by omega)
  have clean : (u:ℝ)^5≤(1/(K:ℝ))*(2:ℝ)^u := by simpa [Real.norm_eq_abs] using grown
  have strong : K*u^5≤2^u := by
    have y := (le_div_iff₀ kp).mp (show (u:ℝ)^5≤(2:ℝ)^u/K by simpa [div_eq_inv_mul,mul_comm] using clean)
    exact_mod_cast (show (K:ℝ)*(u:ℝ)^5≤(2:ℝ)^u by simpa [mul_comm] using y)
  calc
    _ ≤ 1024*(C+1)^2*(2*L)^4 := by gcongr; omega
    _ = K*L^4 := by dsimp [K]; ring
    _ ≤ K*u^5 := Nat.mul_le_mul_left _ fifth
    _ ≤ _ := strong
