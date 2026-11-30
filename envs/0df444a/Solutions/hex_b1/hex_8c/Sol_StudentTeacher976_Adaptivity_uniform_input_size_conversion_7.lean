-- Prove2me | solution 7 for StudentTeacher976.Adaptivity.uniform_input_size_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:27:33.183921+00:00
-- url     : https://prove2.me/submissions/e8d84676-0755-4822-aedf-598dbdec46d1

import Theorems.hex_e4.hex_42.Thm_StudentTeacher976_Adaptivity_uniformly_invertible_exact_input_size_conversion

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ → ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ,0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ)^(1-ε)) :
    ∃ (d : ℕ) (p m : ℕ → ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀ n,1 ≤ p n ∧ p n ≤ (n+1)^d ∧ m n=n*p n) ∧
      ∀ n,0 < n → p n=g (m n) := by
  obtain ⟨d,p,m,u,hp,hm,hu,hb,hmono,hstrict,hform,hinv,hfix,hgrow⟩ :=
    uniformly_invertible_exact_input_size_conversion g hpoly hg ε hε hbound
  exact ⟨d,p,m,hp,hm,hb,fun n hn=>(hfix n hn).2.1⟩
end
