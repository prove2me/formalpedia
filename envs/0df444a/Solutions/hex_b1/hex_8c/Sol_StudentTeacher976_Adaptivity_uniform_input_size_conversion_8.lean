-- Prove2me | solution 8 for StudentTeacher976.Adaptivity.uniform_input_size_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:34:11.580471+00:00
-- url     : https://prove2.me/submissions/6b0bc158-9c08-42c0-8a27-51c049f8c3cc

import Theorems.hex_7f.hex_fd.Thm_StudentTeacher976_Adaptivity_uniform_exact_raw_block_codec

set_option autoImplicit false

section
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
theorem solution (g : ℕ → ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ,0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ)^(1-ε)) :
    ∃ (d : ℕ) (p m : ℕ → ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀ n,1 ≤ p n ∧ p n ≤ (n+1)^d ∧ m n=n*p n) ∧
      ∀ n,0 < n → p n=g (m n) := by
  obtain ⟨d,p,m,u,E,D,hp,hm,hu,hE,hD,hb,hmono,hstrict,hform,hinv,hEform,hDform,hcodec,hfix,hgrow⟩ :=
    uniform_exact_raw_block_codec g hpoly hg ε hε hbound
  exact ⟨d,p,m,hp,hm,hb,fun n hn=>(hfix n hn).2.1⟩
end
