-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.uniform_exact_raw_block_codec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:45:57.287648+00:00
-- url     : https://prove2.me/submissions/04870437-9a37-4b9e-b6d2-edbd602cddbc

import Theorems.hex_3d.hex_6d.Thm_StudentTeacher976_Adaptivity_uniform_raw_block_codec_at_exact_fixed_points
import Theorems.hex_e4.hex_42.Thm_StudentTeacher976_Adaptivity_uniformly_invertible_exact_input_size_conversion

set_option autoImplicit false

section
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
theorem solution (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m u : ℕ→ℕ)(E : List Word→Word)(D : Word→Option (List Word)),
      PolyTimeLength p ∧ PolyTimeLength m ∧ PolyTimeLength u ∧
      ComputableTidilyInPolyTime E (encList encBits) encBits ∧
      ComputableTidilyInPolyTime D encBits (encOption (encList encBits)) ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀s : ℕ,u s=s/resource g s) ∧ (∀n : ℕ,u (m n)=n) ∧
      (∀X : List Word,E X=X.flatten) ∧ (∀x : Word,D x=blockInput g x) ∧
      (∀n : ℕ,0<n → ∀X : List Word,TupleShape n (p n) X →
        (E X).length=m n ∧ D (E X)=some X) ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by
  obtain ⟨d,p,m,u,hp,hm,hu,hb,hmono,hstrict,hform,hinv,hfix,hgrow⟩ :=
    uniformly_invertible_exact_input_size_conversion g hpoly hg ε hε hbound
  obtain ⟨E,D,hE,hD,hEform,hDform,hcodec,hsound⟩ := uniform_raw_block_codec_at_exact_fixed_points g hpoly
  refine ⟨d,p,m,u,E,D,hp,hm,hu,hE,hD,hb,hmono,hstrict,hform,hinv,hEform,hDform,?_,hfix,hgrow⟩
  intro n hn X hX
  have hpp : 0<p n := by have :=(hb n).1;omega
  have he : p n=resource g (n*p n) := by
    unfold resource
    rw [Nat.max_eq_right (show 1≤n*p n by nlinarith)]
    simpa only [(hb n).2.2] using (hfix n hn).2.1
  obtain ⟨hlen,hdec⟩ := hcodec n (p n) hn hpp he X hX
  exact ⟨hlen.trans (hb n).2.2.symm,hdec⟩
end
