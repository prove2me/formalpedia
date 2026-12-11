-- Prove2me | solution 2 for NevoPeevaHallEngine.z_union_residual_isIndep
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:58:49.549642+00:00
-- url     : https://prove2.me/submissions/a77b09d0-5b8a-4014-97bb-501eb173fde0

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_36.hex_f9.Thm_NevoPeevaHallEngine_neighbor_eq_false_iff

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n)
    (z W : Fin n → Bool) (hz : IsIndep G z) (hW : IsIndep G W) :
    IsIndep G (fun v => z v || residualPart G z W v) := by
  intro u v hu hv
  simp only [Bool.or_eq_true, residualPart, Bool.and_eq_true, Bool.not_eq_true'] at hu hv
  rcases hu with huz | ⟨⟨huW, _⟩, huNz⟩
  · rcases hv with hvz | ⟨⟨_, _⟩, hvNz⟩
    · exact hz u v huz hvz
    · exact (neighbor_eq_false_iff G z v).mp hvNz u huz
  · rcases hv with hvz | ⟨⟨hvW, _⟩, _⟩
    · have := (neighbor_eq_false_iff G z u).mp huNz v hvz
      rw [G.symm] at this; exact this
    · exact hW u v huW hvW
