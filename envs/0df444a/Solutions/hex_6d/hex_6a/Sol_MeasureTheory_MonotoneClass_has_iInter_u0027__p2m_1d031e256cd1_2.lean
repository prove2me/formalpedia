-- Prove2me | solution 2 for MeasureTheory.MonotoneClass.has_iInter_u0027__p2m_1d031e256cd1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:14:30.204101+00:00
-- url     : https://prove2.me/submissions/c2b3a9fd-7f24-438f-8a98-fc731411e6cd

import Definitions.hex_ff.hex_f8.Def_BrownianMotion_Auxiliary_SetAlgebra_F000
import Mathlib.Tactic


/-
Copyright (c) 2024 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open MeasurableSpace Set

open MeasureTheory

variable {α : Type*}

/-
This file is ready to be upstreamed to Mathlilb almost as it is, just move the PiSystem section to
the Mathlib.MeasureTheory.PiSystem file, the rest can be put at the end of
Mathlib.MeasureTheory.SetAlgebra as it is.
Remember to update the docstrings of the Mathlib files accordingly.
-/

open MeasureTheory.MonotoneClass

variable (C : MonotoneClass α)

theorem _root_.solution {β} [Nonempty β] [Countable β] [LinearOrder β]
    {A : β → Set α} (hC : ∀ i, C.Has (A i)) (h_mono : Antitone A) :
    C.Has (⋂ i, A i)  := by
  obtain ⟨e, he⟩ := exists_surjective_nat β
  let m : ℕ → β := fun n => Nat.rec (e 0) (fun k b => max b (e (k+1))) n
  have hm : Monotone m := monotone_nat_of_le_succ fun n => le_max_left _ _
  have hge : ∀ n, e n ≤ m n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have : ⋂ i, A i = ⋂ n, A (m n) := by
    refine le_antisymm (le_iInf fun n => iInf_le A (m n)) (le_iInf fun i => ?_)
    obtain ⟨n, hn⟩ := he i
    exact (iInf_le (fun n => A (m n)) n).trans (h_mono (hn ▸ hge n))
  rw [this]
  exact C.has_iInter _ (fun n => hC _) (fun a b hab => h_mono (hm hab))


