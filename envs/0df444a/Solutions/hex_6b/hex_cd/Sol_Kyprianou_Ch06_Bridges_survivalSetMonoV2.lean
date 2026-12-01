-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalSetMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:56:28.775732+00:00
-- url     : https://prove2.me/submissions/57477c53-c6fb-444c-ac26-b369c1c0b17f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_f9.hex_42.Thm_Kyprianou_Ch06_Bridges_survivingTailMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) :
    {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by
  intro w hw
  simp only [Set.mem_setOf_eq] at hw ⊢
  exact Kyprianou.Ch06.Bridges.survivingTailMonoV2 (life w) s t hw
