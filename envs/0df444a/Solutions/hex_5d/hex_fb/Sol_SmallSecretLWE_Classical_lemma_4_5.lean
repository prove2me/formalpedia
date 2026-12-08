-- Prove2me | solution 1 for SmallSecretLWE.Classical.lemma_4_5
-- status  : ACCEPTED   (disprove)
-- author  : @axhoover
-- created : 2026-12-08T00:35:07.204756+00:00
-- url     : https://prove2.me/submissions/dbdb1b00-8e65-4950-be32-446820cf1143

import Mathlib
import Definitions.hex_c1.hex_09.Def_SmallSecretLWE_Classical_Kikuchi

open scoped Classical
open SmallSecretLWE.Classical

theorem solution : ¬ (∀ {n q l : ℕ} [NeZero q] (R : ℝ) (hR : 0 ≤ R) (S : Finset (KVert n q l))
    (hS : IsFaraway R S),
    (S.card : ℝ) ≤ (n.choose l : ℝ) * ((q : ℝ) - 1) ^ l / ((⌊R / 2⌋₊ + l).choose l : ℝ)) := by
  intro h
  have hv : l0 (fun _ : Fin 1 => (1 : ZMod 2)) = 1 := by
    unfold l0
    rw [Finset.card_eq_one]
    exact ⟨0, by ext j; fin_cases j; simp⟩
  have := h (n := 1) (q := 2) (l := 1) 2 (by norm_num) {⟨fun _ => 1, hv⟩}
    (fun u hu v hv' huv => absurd ((Finset.mem_singleton.mp hu).trans
      (Finset.mem_singleton.mp hv').symm) huv)
  have hf : ⌊(2 : ℝ) / 2⌋₊ = 1 := by norm_num
  rw [hf, Finset.card_singleton] at this
  norm_num at this
