-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.bounded_monotone_conversion_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:23:02.899913+00:00
-- url     : https://prove2.me/submissions/821d1e1a-bdde-441a-accc-48ae050d65af

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Theorems.hex_04.hex_87.Thm_StudentTeacher976_Adaptivity_discrete_integer_zero_crossing

set_option autoImplicit false

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (n B : ℕ) (hpos : 1 ≤ g n) (hB : 0 < B) (hend : g (n * B) ≤ B) :
    ∃ k, 0 < k ∧ k ≤ B ∧ k = g (n * k) := by
  have hstart : 0 ≤ sizeGap g n 1 := by
    simp only [sizeGap,Nat.mul_one]
    omega
  have hend' : sizeGap g n B ≤ 0 := by
    simp only [sizeGap]
    omega
  have hstep : ∀ k : ℕ, 1 ≤ k → k < B → 0 < sizeGap g n k → 0 ≤ sizeGap g n (k+1) := by
    intro k hk hkB hgap
    have hfirst : k+1 ≤ g (n*k) := by
      simp only [sizeGap] at hgap
      omega
    have hmono := hg (Nat.mul_le_mul_left n (Nat.le_succ k))
    have hnext : k+1 ≤ g (n*(k+1)) := hfirst.trans hmono
    simp only [sizeGap]
    omega
  obtain ⟨k,hk,hkB,hzero⟩ := discrete_integer_zero_crossing (sizeGap g n) 1 B hB hstart hend' hstep
  refine ⟨k,by omega,hkB,?_⟩
  simp only [sizeGap] at hzero
  omega
end
