-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.inverseClockDenseTimeRepresentationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:09:38.278423+00:00
-- url     : https://prove2.me/submissions/6f79df00-4338-47e8-b60b-7e214d8d6c26

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Order.OrderClosed
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- For monotone clocks the strict inverse can be computed on any dense time set. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s : NNReal) (D : Set NNReal) (hD : Dense D)
    (hm : Monotone (fun t => L t w)) :
    excursionInverseClockV2 L s w =
      ⨅ t : D, if s < L t.val w then (t.val : WithTop NNReal) else ⊤ := by
  unfold excursionInverseClockV2
  apply le_antisymm
  · apply le_iInf
    intro t
    split
    · rename_i ht
      exact sInf_le ⟨t.val, ht, rfl⟩
    · exact le_top
  · apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    by_contra! h
    let a : WithTop NNReal := ⨅ u : D, if s < L u.val w then (u.val : WithTop NNReal) else ⊤
    have ha : (t : WithTop NNReal) < a := h
    obtain ⟨v, hv⟩ : ∃ v : NNReal, t < v ∧ (v : WithTop NNReal) < a := by
      by_cases ha' : a = ⊤
      · exact ⟨t+1, lt_add_of_pos_right t zero_lt_one, by rw [ha']; exact WithTop.coe_lt_top _⟩
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ha'
        have ht' : t < r := WithTop.coe_lt_coe.mp (hr ▸ ha)
        obtain ⟨v, htv, hva⟩ := exists_between ht'
        exact ⟨v, htv, hr.symm ▸ WithTop.coe_lt_coe.mpr hva⟩
    obtain ⟨u, huD, htu, huv⟩ := hD.exists_between hv.1
    have hu : s < L u w := ht.trans_le (hm htu.le)
    have hle : a ≤ (u : WithTop NNReal) := by
      exact (iInf_le (fun z : D => if s < L z.val w then (z.val : WithTop NNReal) else ⊤)
        ⟨u, huD⟩).trans (by simp only [hu, if_true]; exact le_rfl)
    exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr huv).trans hv.2)
