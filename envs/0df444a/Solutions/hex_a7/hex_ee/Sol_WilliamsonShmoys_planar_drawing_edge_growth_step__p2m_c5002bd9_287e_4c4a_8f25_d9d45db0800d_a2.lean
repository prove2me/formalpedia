-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_edge_growth_step__p2m_c5002bd9_287e_4c4a_8f25_d9d45db0800d_a2
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:37:48.821487+00:00
-- url     : https://prove2.me/submissions/e635fc7b-22b0-4cd9-a0dd-cb9955916861

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
open WilliamsonShmoys
set_option autoImplicit false

theorem solution :
    ¬ (∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      (hG : HasPlanarDrawingOn G) (hdisc : ¬ G.Connected),
      ∃ H : SimpleGraph V, G.edgeSet ⊆ H.edgeSet ∧ HasPlanarDrawingOn H ∧
        Nat.card G.edgeSet < Nat.card H.edgeSet) := by
  intro hclaim
  let G : SimpleGraph Empty := ⊥
  have hG : HasPlanarDrawingOn G := by
    refine ⟨fun v => v.elim, fun u v t => u.elim, ?_, ?_, ?_⟩
    · intro x; exact x.elim
    · intro u; exact u.elim
    · intro u; exact u.elim
  have hdisc : ¬ G.Connected := by
    intro hc
    exact hc.nonempty.elim (fun x => x.elim)
  obtain ⟨H, -, -, hlt⟩ := hclaim G hG hdisc
  have hG0 : Nat.card G.edgeSet = 0 := by
    have h : G.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y => exact x.elim
    rw [h]; simp
  have hH0 : Nat.card H.edgeSet = 0 := by
    have h : H.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y => exact x.elim
    rw [h]; simp
  omega
