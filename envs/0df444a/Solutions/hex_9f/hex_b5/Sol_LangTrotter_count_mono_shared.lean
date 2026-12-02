-- Prove2me | solution 1 for LangTrotter.count_mono_shared
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-01T21:16:11.902459+00:00
-- url     : https://prove2.me/submissions/3672d9aa-6318-4e62-ad63-947e2ec1313f

import Mathlib
import Definitions.hex_d7.hex_cf.Def_LangTrotter

open LangTrotter

theorem solution (A B a : ℤ) {M N : ℕ} (hMN : M ≤ N) :
    count A B a M ≤ count A B a N := by
  unfold count
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩
