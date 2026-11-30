-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.uniform_input_size_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:05:20.038184+00:00
-- url     : https://prove2.me/submissions/e83bf6e7-4ec1-4ff9-aedf-bd875b4cfdf4

import Theorems.hex_50.hex_d7.Thm_StudentTeacher976_Adaptivity_explicit_exponent_uniform_input_size_conversion

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ → ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ,0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ)^(1-ε)) :
    ∃ (d : ℕ) (p m : ℕ → ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀ n,1 ≤ p n ∧ p n ≤ (n+1)^d ∧ m n=n*p n) ∧
      ∀ n,0 < n → p n=g (m n) := by
  obtain ⟨d,p,m,hp,hm,hb,hmono,hstrict,hfix,hexp,hgrow⟩ :=
    explicit_exponent_uniform_input_size_conversion g hpoly hg ε hε hbound
  exact ⟨d,p,m,hp,hm,hb,fun n hn=>(hfix n hn).2.1⟩
end
