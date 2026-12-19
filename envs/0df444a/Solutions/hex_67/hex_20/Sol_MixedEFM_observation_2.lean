-- Prove2me | solution 1 for MixedEFM.observation_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:38.526074+00:00
-- url     : https://prove2.me/submissions/4c54306d-b54f-4937-b9b5-059ad2b4c30f

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

open MixedEFM
noncomputable section

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) :
    ∀ q, ∀ h ∈ s.residual, I.utility (F.recipient q) h < 0 := by
  obtain ⟨p, hmax, htie, hp⟩ := hout.2
  have hzero : s.residualValue I (F.recipient p) = 0 := by
    simp [ExpansionState.residualValue, Finset.card_eq_zero.mp hp]
  intro q h hh
  have hnonneg : 0 ≤ s.residualValue I (F.recipient q) :=
    Finset.sum_nonneg fun _ hmem => (Finset.mem_filter.mp hmem).2
  have heq := le_antisymm (hmax F q) (by linarith)
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((htie F q heq).trans hp.le))
  by_contra! hn
  have hm : h ∈ s.Rplus I (F.recipient q) := Finset.mem_filter.mpr ⟨hh,hn⟩
  rw [he] at hm
  exact Finset.notMem_empty _ hm
