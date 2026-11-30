-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.adaptivity_separation_of_advice_total_search_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:58:16.919303+00:00
-- url     : https://prove2.me/submissions/479b50ab-56fa-4e15-9d2f-38ce6eb5d32d

import Theorems.hex_a8.hex_e0.Thm_StudentTeacher976_Adaptivity_presented_separation_under_advised_translation
import Theorems.hex_5c.hex_c4.Thm_StudentTeacher976_Adaptivity_advice_refutation_translation_iff_selectors
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem solution
    (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (hselectors : AdviceSelectorTranslation.SelectorCollapse i) :
    ¬ ST i (fun m => r m+1) (fun _ => 1) ⊆ ST i r q := by
  intro hsubset
  obtain ⟨R,P,hupper,hno⟩ := presented_separation_under_advised_translation i hardness r q hr hq
  have hR : R ∈ ST i (fun m => r m+1) (fun _ => 1) := ⟨P,hupper⟩
  obtain ⟨Q,g,hg,hs,hw⟩ := hsubset hR
  exact hno Q ⟨g,hg,hs,hw⟩
    ((advice_refutation_translation_iff_selectors i).mpr hselectors R P Q)
