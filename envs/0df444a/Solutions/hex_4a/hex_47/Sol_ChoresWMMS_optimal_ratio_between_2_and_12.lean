-- Prove2me | solution 1 for ChoresWMMS.optimal_ratio_between_2_and_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:31:45.878145+00:00
-- url     : https://prove2.me/submissions/2247f298-cc96-45cc-bfc5-405d14072344

import Theorems.hex_4c.hex_92.Thm_ChoresWMMS_exists_twelve_wmms
import Theorems.hex_22.hex_ed.Thm_ChoresWMMS_theorem_4

open ChoresWMMS in
theorem solution :
    (12 : ℝ) ∈ {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A} ∧
    (∀ ρ ∈ {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A}, 2 ≤ ρ) ∧
    2 ≤ sInf {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A} ∧
    sInf {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A} ≤ 12 := by
  set S := {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A} with hS
  have h12 : (12 : ℝ) ∈ S := by
    intro n m _ I hI
    exact exists_twelve_wmms (Fin n) (Fin m) I hI
  have hlow : ∀ ρ ∈ S, 2 ≤ ρ := by
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    set ε := min ((2 - ρ) / 2) (1 / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hρε : ρ < 2 - ε := by
      have := min_le_left ((2 - ρ) / 2) (1 / 2); linarith
    obtain ⟨n, m, hn, I, hI, -, -, hno⟩ := theorem_4 ε hε0 hε1
    obtain ⟨A, hA⟩ := hρ n m I hI
    exact hno A ρ hρε hA
  have hne : S.Nonempty := ⟨12, h12⟩
  have hbdd : BddBelow S := ⟨2, fun ρ hρ => hlow ρ hρ⟩
  exact ⟨h12, hlow, le_csInf hne hlow, csInf_le hbdd h12⟩
