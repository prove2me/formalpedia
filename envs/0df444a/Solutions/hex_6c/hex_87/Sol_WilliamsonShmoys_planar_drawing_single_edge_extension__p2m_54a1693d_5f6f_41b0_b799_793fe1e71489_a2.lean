-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_single_edge_extension__p2m_54a1693d_5f6f_41b0_b799_793fe1e71489_a2
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:37:05.234466+00:00
-- url     : https://prove2.me/submissions/5cfb0fee-cd73-46a9-8270-ce762322fd2b

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

open WilliamsonShmoys

theorem solution :
    ¬ (∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
      (hDisconnected : ¬ G.Connected),
      ∃ H : SimpleGraph V, G ≤ H ∧ ¬ H ≤ G ∧
        WilliamsonShmoys.HasPlanarDrawingOn H) := by
  intro hclaim
  let G : SimpleGraph Empty := ⊥
  have hG : WilliamsonShmoys.HasPlanarDrawingOn G := by
    refine ⟨fun v => v.elim, fun u v t => u.elim, ?_, ?_, ?_⟩
    · intro x; exact x.elim
    · intro u; exact u.elim
    · intro u; exact u.elim
  have hDisconnected : ¬ G.Connected := by
    intro hc
    exact hc.nonempty.elim (fun x => x.elim)
  obtain ⟨H, -, hnotHG, -⟩ := hclaim G hG hDisconnected
  have hHG : H ≤ G := by intro x y h; exact x.elim
  exact hnotHG hHG
