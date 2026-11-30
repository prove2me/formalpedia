-- Prove2me | solution 1 for PositivityTheory.Groth.ChartWirtingerDerivatives.uni_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:25:10.052123+00:00
-- url     : https://prove2.me/submissions/ed89472f-badd-4468-93f3-47960d8920a9

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.ChartWirtingerDerivatives
namespace PositivityTheory.Groth.ChartWirtingerDerivatives
theorem _root_.solution {M I C : Type*} (L : M ≃ I) (c : M → C) (w : M → ℕ) (b : C → ℕ) (f : M → I →₀ ℤ)
    (hb : ∀ m, w m ≤ b (c m)) (h1 : ∀ m, f m (L m) = 1)
    (hlt : ∀ m n, f m (L n) ≠ 0 → c m = c n ∧ (m = n ∨ w m < w n)) :
    ∀ n, ∃ a : M →₀ ℤ, (∀ m ∈ a.support, c m = c n) ∧
      Finsupp.linearCombination ℤ f a = Finsupp.single (L n) 1 := by
  classical
  intro n
  suffices key : ∀ d n, b (c n) - w n = d → ∃ a : M →₀ ℤ, (∀ m ∈ a.support, c m = c n) ∧
      Finsupp.linearCombination ℤ f a = Finsupp.single (L n) 1 from key _ n rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n hd
    set v : I →₀ ℤ := Finsupp.single (L n) 1 - f n with hv
    have hvsupp : ∀ i ∈ v.support, c (L.symm i) = c n ∧
        b (c (L.symm i)) - w (L.symm i) < d := by
      intro i hi
      have hvi : v i ≠ 0 := Finsupp.mem_support_iff.1 hi
      set m := L.symm i with hm
      have hi' : i = L m := by rw [hm, Equiv.apply_symm_apply]
      have hne : m ≠ n := by
        intro hmn
        apply hvi
        rw [hi', hmn, hv, Finsupp.sub_apply, Finsupp.single_eq_same, h1, sub_self]
      have hf : f n (L m) ≠ 0 := by
        intro hf0
        apply hvi
        rw [hi', hv, Finsupp.sub_apply, hf0, sub_zero, Finsupp.single_apply, if_neg]
        intro heq
        exact hne (L.injective heq).symm
      obtain ⟨hc, hw⟩ := hlt n m hf
      rcases hw with hw | hw
      · exact absurd hw.symm hne
      · refine ⟨hc.symm, ?_⟩
        have hbm := hb m
        rw [← hc] at hbm ⊢
        omega
    have hex : ∀ i ∈ v.support, ∃ a : M →₀ ℤ, (∀ m ∈ a.support, c m = c n) ∧
        Finsupp.linearCombination ℤ f a = Finsupp.single i 1 := by
      intro i hi
      obtain ⟨hc, hlt'⟩ := hvsupp i hi
      obtain ⟨a, ha1, ha2⟩ := ih _ hlt' (L.symm i) rfl
      refine ⟨a, fun m hm => (ha1 m hm).trans hc, ?_⟩
      rw [ha2, Equiv.apply_symm_apply]
    choose! g hg1 hg2 using hex
    refine ⟨Finsupp.single n 1 + ∑ i ∈ v.support, v i • g i, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_union.1 (Finsupp.support_add hm) with hm1 | hm1
      · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hm1
        rw [hm1]
      · obtain ⟨i, hi, hmi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hm1)
        exact hg1 i hi m (Finsupp.support_smul hmi)
    · rw [map_add, map_sum, Finsupp.linearCombination_single, one_smul]
      rw [Finset.sum_congr rfl (fun i hi => by rw [map_smul, hg2 i hi])]
      have hsum : ∑ i ∈ v.support, v i • Finsupp.single i (1 : ℤ) = v := by
        conv_rhs => rw [← Finsupp.sum_single v]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsum, hv]
      abel
end PositivityTheory.Groth.ChartWirtingerDerivatives
