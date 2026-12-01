-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailResidualLtIffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:48:22.992407+00:00
-- url     : https://prove2.me/submissions/4b3d665b-6ea7-4e3b-9444-4e5c2f5b5f8b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (life : WithTop NNReal) (s t : NNReal)
    (hfin : life ≠ ⊤) (hle : s ≤ life.untopD 0) :
    (t : WithTop NNReal) < (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) ↔ ((s + t : NNReal) : WithTop NNReal) < life := by
  have hif : (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) = ((((life.untopD 0 - s : NNReal))) : WithTop NNReal) := by
    simp [hfin]
  rw [hif]
  obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hne : (a : WithTop NNReal) ≠ ⊤ := WithTop.coe_ne_top
  simp only [WithTop.untopD_coe] at hle ⊢
  rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe]
  constructor
  · intro ht
    have hadd : s + t < s + (a - s) := by gcongr
    rwa [add_tsub_cancel_of_le hle] at hadd
  · intro ht
    have h1 : s + t < s + (a - s) := by
      rwa [add_tsub_cancel_of_le hle]
    exact lt_of_add_lt_add_left h1
