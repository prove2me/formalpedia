-- Prove2me | solution 1 for OnlineSelfishLB.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:19:29.24259+00:00
-- url     : https://prove2.me/submissions/814144a9-6140-4c4f-9eb3-d928e74fdf8b

import Mathlib
import Theorems.hex_6e.hex_a2.Thm_OnlineSelfishLB_lqMech_props
import Theorems.hex_d4.hex_91.Thm_OnlineSelfishLB_lqTop_props
import Theorems.hex_cd.hex_a2.Thm_OnlineSelfishLB_lqMech_polytime

open OnlineSelfishLB BlottoFPTAS.Main.BitRAM

theorem solution :
    ∀ q : ℝ, 1 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∃ (F : (m : ℕ) → Mechanism m) (Pa Pp : Program) (Ct K : ℕ),
        ((∃ r : ℚ, (r : ℝ) = q) → IsPolyTimeImpl F Pa Pp Ct K) ∧
        ∀ m : ℕ, 0 < m →
          IsValid (F m).alg ∧ MachineTruthful (F m).alg (F m).pay ∧
            JobTruthful (F m).alg (F m).fee ∧
            ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
              expObj (F m).alg s p (fun ω => lqNorm q (completion s p ω)) ≤
                  C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) *
                    optLq q s p ∧
                1 - 1 / (m : ℝ) ^ 2 ≤
                  probEvent (F m).alg s p (fun ω => lqNorm q (completion s p ω) ≤
                    C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) *
                      (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) * optLq q s p) := by
  intro q hq
  rcases eq_or_lt_of_le hq with h1 | h1
  · -- `q = 1`: the fastest-group mechanism
    subst h1
    obtain ⟨C, hC, hP⟩ := lqTop_props 1 le_rfl
    obtain ⟨Pa, Pp, Ct, K, hT⟩ := lqMech_polytime 1 1 le_rfl le_rfl true
    refine ⟨C, hC, fun m => lqMech 1 1 true m, Pa, Pp, Ct, K, fun _ => ?_, hP⟩
    have e : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [e] at hT
    exact hT
  · -- `q > 1`
    by_cases hr : ∃ r : ℚ, (r : ℝ) = q
    · obtain ⟨r, hrq⟩ := hr
      set g : ℚ := r / (r - 1) with hg
      have hr1 : 1 < r := by exact_mod_cast (hrq ▸ h1 : (1 : ℝ) < (r : ℝ))
      have hg1 : 1 ≤ g := by
        rw [hg, le_div_iff₀ (by linarith)]; linarith
      have hgnum : 0 ≤ g.num := Rat.num_nonneg.mpr (by linarith)
      set a : ℕ := g.num.toNat with ha
      set d : ℕ := g.den with hd
      have hd1 : 1 ≤ d := g.den_pos
      have haz : (a : ℤ) = g.num := by rw [ha]; exact Int.toNat_of_nonneg hgnum
      have hga : (g : ℝ) = (a : ℝ) / d := by
        have h := Rat.num_div_den g
        have : (g : ℝ) = (((g.num : ℚ) / (g.den : ℚ) : ℚ) : ℝ) := by rw [h]
        rw [this, ← haz]; push_cast; rfl
      have hqg : q / (q - 1) = (a : ℝ) / d := by
        rw [← hga, hg, ← hrq]; push_cast; rfl
      have hda : d ≤ a := by
        have h2 : (1 : ℝ) ≤ (a : ℝ) / d := by rw [← hga]; exact_mod_cast hg1
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        rw [le_div_iff₀ hd0, one_mul] at h2
        exact_mod_cast h2
      obtain ⟨C, hC, hP⟩ := lqMech_props q h1 d hd1
      obtain ⟨Pa, Pp, Ct, K, hT⟩ := lqMech_polytime a d hd1 hda false
      refine ⟨C, hC, fun m => lqMech (q / (q - 1)) d false m, Pa, Pp, Ct, K, fun _ => ?_, hP⟩
      rw [hqg]; exact hT
    · obtain ⟨C, hC, hP⟩ := lqMech_props q h1 1 le_rfl
      refine ⟨C, hC, fun m => lqMech (q / (q - 1)) 1 false m, [], [], 0, 0,
        fun h => absurd h hr, hP⟩
