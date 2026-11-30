-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.explicit_exponent_uniform_input_size_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:08:59.671826+00:00
-- url     : https://prove2.me/submissions/df9e2719-98fd-4eee-8b6d-ff88e8767280

import Theorems.hex_0a.hex_b5.Thm_StudentTeacher976_Adaptivity_sublinear_fixed_point_exponent_bound
import Theorems.hex_71.hex_d3.Thm_StudentTeacher976_Adaptivity_least_monotone_uniform_input_size_conversion

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      (∀n : ℕ,0<n → (p n : ℝ)≤(n : ℝ)^((1-ε)/ε)) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by
  obtain ⟨d,p,m,hp,hm,hb,hmono,hstrict,hfix,hgrow⟩ :=
    least_monotone_uniform_input_size_conversion g hpoly hg ε hε hbound
  refine ⟨d,p,m,hp,hm,hb,hmono,hstrict,hfix,?_,hgrow⟩
  intro n hn
  apply sublinear_fixed_point_exponent_bound g ε hε (fun s hs=>(hbound s hs).2) n (p n) hn
    (by have := (hb n).1;omega)
  have hf : p n=g (m n) := (hfix n hn).2.1
  rwa [(hb n).2.2] at hf
end
