-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.totalLocalTimeMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:05:28.004251+00:00
-- url     : https://prove2.me/submissions/60f86202-1a82-44fa-b7ef-c827d6b298ab

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- A nondecreasing measurable clock has measurable total local time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal)
    (hm : ∀ w, Monotone (fun t => L t w))
    (hL : ∀ t, Measurable (L t)) :
    Measurable (totalLocalTimeV2 L) := by
  have he : totalLocalTimeV2 L =
      fun w => ⨆ n : Nat, (L (n : NNReal) w : WithTop NNReal) := by
    funext w
    unfold totalLocalTimeV2
    apply le_antisymm
    · apply iSup_le
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact le_trans (by exact_mod_cast hm w hn) (le_iSup _ n)
    · exact iSup_le fun n => le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) (n : NNReal)
  rw [he]
  exact Measurable.iSup fun n => WithTop.measurable_coe.comp (hL (n : NNReal))
