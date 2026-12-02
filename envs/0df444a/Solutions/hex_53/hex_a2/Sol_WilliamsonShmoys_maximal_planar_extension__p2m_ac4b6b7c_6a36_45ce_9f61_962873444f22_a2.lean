-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_extension__p2m_ac4b6b7c_6a36_45ce_9f61_962873444f22_a2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:40.844749+00:00
-- url     : https://prove2.me/submissions/1f3cbb02-72f5-4064-af41-ea6caa86142c

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Preorder.Finite
set_option autoImplicit false
private theorem finite_maximal_extension {α : Type*} [Preorder α] [Finite α]
    (P : α → Prop) {a : α} (ha : P a) :
    ∃ b, a ≤ b ∧ P b ∧ ∀ c, b ≤ c → P c → c ≤ b := by
  obtain ⟨b, hab, hb⟩ := Finite.exists_le_maximal ha
  exact ⟨b, hab, hb.1, fun c hbc hc => hb.2 hc hbc⟩

theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hV : 3 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V,
      (∀ u v, G.Adj u v → H.Adj u v) ∧
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      (∀ K : SimpleGraph V, (∀ u v, H.Adj u v → K.Adj u v) →
        WilliamsonShmoys.HasPlanarDrawingOn K →
        (∀ u v, K.Adj u v → H.Adj u v)) := by
  obtain ⟨H, hGH, hH, hmax⟩ := finite_maximal_extension
    (fun H : SimpleGraph V => WilliamsonShmoys.HasPlanarDrawingOn H) hG
  refine ⟨H, (fun u v huv => hGH huv), hH, ?_⟩
  intro K hHK hK u v huv
  exact hmax K (fun u v huv => hHK u v huv) hK huv
