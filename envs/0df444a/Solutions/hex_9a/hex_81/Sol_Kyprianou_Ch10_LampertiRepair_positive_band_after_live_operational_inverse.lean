-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.positive_band_after_live_operational_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:52:18.620665+00:00
-- url     : https://prove2.me/submissions/e9f2ea19-b572-43f5-8474-2a5083898ec2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : Time → Mass) (A : Time → Mass) (u : Time)
    (hRight : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → (Y s = 0 ∨ Y s = ⊤) → Y t = Y s)
    (hBand : ∀ b : Time, (∀ r ≤ b, Y r ∈ Ioo (0 : Mass) ⊤) →
      ∃ d D : Time, 0 < d ∧ d ≤ D ∧ ∀ r ≤ b, (d : Mass) ≤ Y r ∧ Y r ≤ (D : Mass))
    (hInv : Clock.inverse A (u : Mass) ≠ ⊤)
    (hValue : Y (Clock.inverse A (u : Mass)).toNNReal ∈ Ioo (0 : Mass) ⊤) :
    ∃ b d D : Time, (u : Mass) < A b ∧ 0 < d ∧ d ≤ D ∧
      ∀ r ≤ b, (d : Mass) ≤ Y r ∧ Y r ≤ (D : Mass) := by
  let θ := Clock.inverse A (u : Mass)
  let a := θ.toNNReal
  have ha : (a : Mass) = θ := ENNReal.coe_toNNReal hInv
  have hN : {t : Time | Y t ∈ Ioo (0 : Mass) ⊤} ∈ 𝓝[≥] a :=
    (hRight a).tendsto (Ioo_mem_nhds hValue.1 hValue.2)
  obtain ⟨r,har,hr⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hN
  obtain ⟨b,hb,hbr⟩ := sInf_lt_iff.mp
    (show θ < (r : Mass) from by rw [← ha]; exact ENNReal.coe_lt_coe.mpr har)
  have hc : (b.toNNReal : Mass) = b := ENNReal.coe_toNNReal hb.1
  have hLo : a ≤ b.toNNReal := ENNReal.coe_le_coe.mp (by rw [ha,hc]; exact sInf_le hb)
  have hHi : b.toNNReal < r := ENNReal.coe_lt_coe.mp (hc.symm ▸ hbr)
  have hB : Y b.toNNReal ∈ Ioo (0 : Mass) ⊤ := hr ⟨hLo,hHi⟩
  have hEvery (s : Time) (hs : s ≤ b.toNNReal) : Y s ∈ Ioo (0 : Mass) ⊤ := by
    refine ⟨bot_lt_iff_ne_bot.mpr ?_,lt_top_iff_ne_top.mpr ?_⟩
    · intro he
      exact hB.1.ne' ((hAbs s b.toNNReal hs (Or.inl he)).trans he)
    · intro he
      exact hB.2.ne ((hAbs s b.toNNReal hs (Or.inr he)).trans he)
  obtain ⟨d,D,hd,hdD,hE⟩ := hBand b.toNNReal hEvery
  exact ⟨b.toNNReal,d,D,hb.2,hd,hdD,hE⟩

