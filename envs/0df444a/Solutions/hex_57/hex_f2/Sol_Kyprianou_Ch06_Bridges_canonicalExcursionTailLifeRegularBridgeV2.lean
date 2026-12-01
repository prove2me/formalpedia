-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionTailLifeRegularBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T23:58:08.783005+00:00
-- url     : https://prove2.me/submissions/1adff165-95df-48ed-bb42-d70e412c42ab

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T0 s : NNReal)
    (hTot : totalLocalTimeV2 L w = (s : WithTop NNReal) + totalLocalTimeV2 (fun t z => L (T0 + t) z - L T0 z) w) :
    (if totalLocalTimeV2 L w = ⊤ then (⊤ : WithTop NNReal)
      else ((((totalLocalTimeV2 L w).untopD 0 - s : NNReal)) : WithTop NNReal)) =
      totalLocalTimeV2 (fun t z => L (T0 + t) z - L T0 z) w := by
  set S := totalLocalTimeV2 (fun t z => L (T0 + t) z - L T0 z) w with hSdef
  by_cases hlife : totalLocalTimeV2 L w = ⊤
  · rw [if_pos hlife]
    have hS : S = ⊤ := by
      by_contra hSne
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hSne
      rw [←hy] at hTot
      simp at hTot
      rw [hlife] at hTot
      exact WithTop.coe_ne_top hTot.symm
    exact hS.symm
  · rw [if_neg hlife]
    have hSne : S ≠ ⊤ := by
      intro hS
      rw [hS] at hTot
      simp at hTot
      exact hlife hTot
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hlife
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hSne
    rw [←ht, ←hy] at hTot
    simp at hTot
    have hst : t = s + y := by
      have h2 : (t : WithTop NNReal) = ((s + y : NNReal) : WithTop NNReal) := by
        simpa using hTot
      exact WithTop.coe_injective h2
    rw [←ht]
    simp only [WithTop.untopD_coe]
    rw [hst]
    have hsub : s + y - s = y := add_tsub_cancel_left s y
    rw [hsub]
    exact hy
