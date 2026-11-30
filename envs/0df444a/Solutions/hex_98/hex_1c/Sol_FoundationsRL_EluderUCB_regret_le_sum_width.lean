-- Prove2me | solution 1 for FoundationsRL.EluderUCB.regret_le_sum_width
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:16:07.707294+00:00
-- url     : https://prove2.me/submissions/25ec8f81-e249-43d1-9319-04a8fe4d5902

import Mathlib
import Definitions.hex_be.hex_d2.Def_FoundationsRL_EluderUCB_regret
import Definitions.hex_25.hex_ea.Def_FoundationsRL_EluderUCB_IsGeneralizedUCBRun
import Definitions.hex_29.hex_dd.Def_FoundationsRL_EluderUCB_width
import Theorems.hex_0f.hex_21.Thm_FoundationsRL_EluderUCB_regret_le_upper_confidence_width

open FoundationsRL.EluderUCB

theorem solution {Act : Type*} (F : Set (Act → ℝ)) (hfin : F.Finite)
    (hF : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) (β : ℝ)
    (fstar : Act → ℝ) (T : ℕ) (π : ℕ → Act) (r : ℕ → ℝ) (fhat : ℕ → Act → ℝ)
    (hrun : IsGeneralizedUCBRun F β T π r fhat)
    (hmem : ∀ t ∈ Finset.Icc 1 T, fstar ∈ confidenceSet F β π r t (fhat t))
    (hsub : ∀ t ∈ Finset.Icc 1 T, ∀ f ∈ confidenceSet F β π r t (fhat t),
      ∑ i ∈ Finset.Ico 1 t, (f (π i) - fstar (π i)) ^ 2 ≤ 4 * β) :
    regret fstar T π ≤ ∑ t ∈ Finset.Icc 1 T, (width F fstar (4 * β) π t (π t)).toReal := by
  refine (regret_le_upper_confidence_width F hfin β fstar T π r fhat hrun hmem).trans ?_
  apply Finset.sum_le_sum
  intro t ht
  set S := confidenceSet F β π r t (fhat t) with hS
  have hSF : S ⊆ F := fun f hf => hf.1
  have hfs : fstar ∈ S := hmem t ht
  have hfsF : fstar ∈ F := hSF hfs
  have himfin : ((fun f : Act → ℝ => f (π t)) '' S).Finite := (hfin.subset hSF).image _
  have himne : ((fun f : Act → ℝ => f (π t)) '' S).Nonempty := ⟨_, fstar, hfs, rfl⟩
  obtain ⟨f, hf, hfeq⟩ := himne.csSup_mem himfin
  have hucb : ucbIndex F β π r t (fhat t) (π t) = f (π t) := by
    unfold ucbIndex; rw [← hS]; exact hfeq.symm
  rw [hucb]
  have hle : ((f (π t) - fstar (π t) : ℝ) : EReal) ≤ width F fstar (4 * β) π t (π t) := by
    unfold width
    exact le_iSup₂_of_le (f := fun (g : Act → ℝ)
      (_ : g ∈ F ∧ ∑ i ∈ Finset.Ico 1 t, (g (π i) - fstar (π i)) ^ 2 ≤ 4 * β) =>
        ((g (π t) - fstar (π t) : ℝ) : EReal)) f ⟨hSF hf, hsub t ht f hf⟩ le_rfl
  have hw1 : width F fstar (4 * β) π t (π t) ≤ (1 : ℝ) := by
    unfold width
    refine iSup₂_le fun g hg => ?_
    have h1 := hF g hg.1 (π t)
    have h2 := hF fstar hfsF (π t)
    exact EReal.coe_le_coe_iff.2 (by linarith [h1.2, h2.1])
  have := EReal.toReal_le_toReal hle (EReal.coe_ne_bot _)
    (ne_top_of_le_ne_top (EReal.coe_ne_top 1) hw1)
  rw [EReal.toReal_coe] at this
  exact this
