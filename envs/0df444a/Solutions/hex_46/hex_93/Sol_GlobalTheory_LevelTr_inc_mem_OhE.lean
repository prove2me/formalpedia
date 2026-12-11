-- Prove2me | solution 1 for GlobalTheory.LevelTr.inc_mem_OhE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:21:48.619463+00:00
-- url     : https://prove2.me/submissions/1c5f64dd-52f4-4070-9f54-41a5efc8b5a6

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3

set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH
noncomputable section

theorem solution {D : D7} {e : D.host.E} (he : IsIntegral ℤ e) : Formalism.MainNotions.StandardLatticesGL3.inc D e ∈ Formalism.MainNotions.StandardLatticesGL3.OhE D := by
  unfold Formalism.MainNotions.StandardLatticesGL3.inc Formalism.MainNotions.StandardLatticesGL3.OhE
  unfold Formalism.UG.inclE Formalism.UG.tensInt
  apply Subring.subset_closure
  left
  have hmem : e ∈ Formalism.UG.intOE D.host.E := by
    unfold Formalism.UG.intOE
    exact ⟨⟨e, he⟩, rfl⟩
  exact ⟨⟨e, hmem⟩, rfl⟩
