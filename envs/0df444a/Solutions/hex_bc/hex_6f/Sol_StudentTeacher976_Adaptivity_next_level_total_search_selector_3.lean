-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.next_level_total_search_selector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:50:47.432155+00:00
-- url     : https://prove2.me/submissions/b09e0214-885d-4f51-97d2-7bc7309b193d

import Theorems.hex_eb.hex_73.Thm_StudentTeacher976_Adaptivity_exact_length_total_search_normalization_preserves_uniform_and_advised_selectors
import Theorems.hex_26.hex_3a.Thm_StudentTeacher976_Adaptivity_next_level_bounded_witness_search

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TotalSearchViaExactNormalization
open QAdvFew.PoQOracle

theorem selector (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    ∃ G : Word→Word,InFP (i+1) G ∧ ∀ x,T x (G x) := by
  obtain ⟨U,E,D,hU,hUt,hUp,_hE,_hD,_hEnc,_hDec,huniform,_hadv⟩ :=
    exact_length_total_search_normalization_preserves_uniform_and_advised_selectors i T hT htotal b hbound
  obtain ⟨Dec,G,_hDec,hG,hGs⟩ := next_level_bounded_witness_search i U hU (2*b)
  have hselect (x : Word) : U x (G x) := by
    obtain ⟨z,hz⟩ := hUt x
    have hex : ∃ z : Word,z.length=(2*b).eval x.length ∧ U x z := ⟨z,hUp x z hz,hz⟩
    exact (hGs x).2.2 ((hGs x).2.1.mpr hex)
  exact (huniform (i+1)).mp ⟨G,hG,hselect⟩
end StudentTeacher976.Adaptivity.TotalSearchViaExactNormalization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    ∃ G : Word → Word,InFP (i+1) G ∧ ∀ x,T x (G x) := TotalSearchViaExactNormalization.selector i T hT htotal b hbound
end
