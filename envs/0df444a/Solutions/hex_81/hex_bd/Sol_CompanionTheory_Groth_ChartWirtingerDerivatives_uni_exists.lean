-- Prove2me | solution 1 for CompanionTheory.Groth.ChartWirtingerDerivatives.uni_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:52.204582+00:00
-- url     : https://prove2.me/submissions/a5577311-80ed-4cf8-b147-4f05dceb9448

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_cd.hex_35.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriSupportedLe
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.ChartWirtingerDerivatives
namespace CompanionTheory.Groth.ChartWirtingerDerivatives
theorem _root_.solution {M I C : Type*} (L : M ≃ I) (c : M → C) (w : M → ℕ) (b : C → ℕ) (f : M → I →₀ ℤ)
    (hb : ∀ m, w m ≤ b (c m)) (h1 : ∀ m, f m (L m) = 1)
    (hlt : ∀ m n, f m (L n) ≠ 0 → c m = c n ∧ (m = n ∨ w m < w n)) :
    ∀ n, ∃ a : M →₀ ℤ, (∀ m ∈ a.support, c m = c n) ∧
      Finsupp.linearCombination ℤ f a = Finsupp.single (L n) 1 := by
  classical
  suffices H : ∀ d n, b (c n) - w n ≤ d → ∃ a : M →₀ ℤ, a ∈ Finsupp.supported ℤ ℤ {m | c m = c n} ∧
      Finsupp.linearCombination ℤ f a = Finsupp.single (L n) 1 by
    intro n
    obtain ⟨a, ha, ha'⟩ := H _ n le_rfl
    exact ⟨a, fun m hm => (Finsupp.mem_supported _ _).1 ha hm, ha'⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro n hn
  have H : ∀ i ∈ (f n).support.erase (L n), ∃ a : M →₀ ℤ,
      a ∈ Finsupp.supported ℤ ℤ {m | c m = c n} ∧
      Finsupp.linearCombination ℤ f a = Finsupp.single i 1 := by
    intro i hi
    obtain ⟨hne, hi⟩ := Finset.mem_erase.1 hi
    have hf : f n (L (L.symm i)) ≠ 0 := by
      rw [L.apply_symm_apply]; exact Finsupp.mem_support_iff.1 hi
    obtain ⟨hc, hw⟩ := hlt n (L.symm i) hf
    have hw' : w n < w (L.symm i) :=
      hw.resolve_left fun h => hne (by rw [h, L.apply_symm_apply])
    have hb' := hb (L.symm i)
    have hlt' : b (c (L.symm i)) - w (L.symm i) < d := by
      rw [hc] at hn; omega
    obtain ⟨a, ha, ha'⟩ := ih _ hlt' (L.symm i) le_rfl
    refine ⟨a, ?_, by rw [ha', L.apply_symm_apply]⟩
    rwa [hc]
  choose! g hg hg' using H
  refine ⟨Finsupp.single n 1 - ∑ i ∈ (f n).support.erase (L n), f n i • g i, ?_, ?_⟩
  · exact Submodule.sub_mem _ (Finsupp.single_mem_supported ℤ _ rfl)
      (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hg i hi))
  · have hs : ∑ i ∈ (f n).support.erase (L n), Finsupp.linearCombination ℤ f (f n i • g i) =
        ∑ i ∈ (f n).support.erase (L n), f n i • Finsupp.single i (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi => by rw [map_smul, hg' i hi]
    have hsplit : f n = Finsupp.single (L n) 1 +
        ∑ i ∈ (f n).support.erase (L n), f n i • Finsupp.single i (1 : ℤ) := by
      conv_lhs => rw [← Finsupp.sum_single (f n)]
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _
        (Finsupp.mem_support_iff.2 (by rw [h1]; exact one_ne_zero)), h1]
      simp_rw [Finsupp.smul_single_one]
    rw [map_sub, map_sum, Finsupp.linearCombination_single, one_smul, hs]
    exact (eq_sub_of_add_eq hsplit.symm).symm
end CompanionTheory.Groth.ChartWirtingerDerivatives
