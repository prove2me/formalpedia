-- Prove2me | solution 1 for RecoveryStorage3SUM.Certified.claim_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:23.49167+00:00
-- url     : https://prove2.me/submissions/a27a7fe0-d547-40ba-a1ad-4ceb70637171

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified
import Theorems.hex_79.hex_5e.Thm_RecoveryStorage3SUM_Certified_claim_5_1

set_option autoImplicit false

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified in
theorem solution {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p) :
    (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c →
      ∀ A' B' : Finset ℤ, A' ⊆ A → B' ⊆ B →
        (0 < zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c ↔
          ∃ a ∈ A', ∃ b ∈ B', a + b = c)) ∧
    (CleanFor B R run.p c →
      recoverOutput B R run inv cap (residue run.p c) = unmarkedClass A B R run.p (residue run.p c) →
      Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c) := by
  obtain ⟨-, h2, h3⟩ := claim_5_1 B R run inv cap c hp
  refine ⟨fun hc A' B' hA hB => ?_, fun hcl hout => ?_⟩
  · rw [h3 hc A' B' hA hB]
    unfold countIn
    constructor
    · intro h
      have hne : ((A' ×ˢ B').filter fun x => x.1 + x.2 = c).Nonempty :=
        Finset.card_pos.mp (by exact_mod_cast h)
      obtain ⟨x, hx⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      exact ⟨x.1, hx.1.1, x.2, hx.1.2, hx.2⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      have : 0 < ((A' ×ˢ B').filter fun x => x.1 + x.2 = c).card :=
        Finset.card_pos.mpr ⟨(a, b), by simp [ha, hb, hab]⟩
      exact_mod_cast this
  · refine h2.mpr (fun x hx hne => ?_)
    rw [hout]
    simp only [resClass, Finset.mem_filter] at hx
    simp only [unmarkedClass, Finset.mem_filter]
    refine ⟨hx.1, hx.2, fun hm => hne (hcl _ hm ?_)⟩
    exact hx.2
