-- Prove2me | solution 1 for DemandTypeContracts.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:32:04.153489+00:00
-- url     : https://prove2.me/submissions/ccc7aab1-5fb8-465c-8c54-3c9bbf3bad33

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open DemandTypeContracts

theorem solution :
    ∃ (n : ℕ) (V V' : Cover n), 0 < n ∧ IsDemandCover V ∧ IsDemandCover V' ∧
      V ≠ V' ∧ demandType V = demandType V' ∧ (demandType V).Nonempty := by
  have hneg : ∀ {v : SignedVector 1}, IsTernary v → IsTernary (-v) := by
    intro v hv i
    rcases hv i with h | h | h <;> simp [h]
  refine ⟨1, {v | IsTernary v ∧ v ≠ 0}, {v | IsTernary v}, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun v hv => hv.1, fun v hv => ⟨hneg hv.1, neg_ne_zero.mpr hv.2⟩⟩
  · exact ⟨fun v hv => hv, fun v hv => hneg hv⟩
  · intro h
    have : (0 : SignedVector 1) ∈ ({v | IsTernary v} : Set (SignedVector 1)) := by
      intro i; simp
    rw [← h] at this
    exact this.2 rfl
  · ext f
    simp only [demandType, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun v hv => (h2 hv).1⟩
    · rintro ⟨h1, _⟩; exact ⟨h1, fun v hv => ⟨hv.1, hv.2.1⟩⟩
  · exact ⟨fun _ => 0, fun _ => le_refl _, fun v hv => ⟨hv.1, hv.2.1⟩⟩
