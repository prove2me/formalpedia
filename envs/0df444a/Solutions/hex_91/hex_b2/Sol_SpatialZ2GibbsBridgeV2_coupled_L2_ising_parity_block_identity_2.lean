-- Prove2me | solution 2 for SpatialZ2GibbsBridgeV2.coupled_L2_ising_parity_block_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:58:15.698273+00:00
-- url     : https://prove2.me/submissions/a6b6353a-8bad-4535-9263-ba8f276a91f2

import Mathlib
import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
open SpatialZ2GibbsBridgeV2

theorem solution (a b g : Int) :
    let Kt := dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)
    let g2 := g * g
    let g4 := g2 * g2
    let d_pp := (a * a + b * b) * g4
    let d_pm := a * a + b * b
    let off_e := 2 * a * b * g2
    let ev_o1 := (a * a - b * b) * g4
    let ev_o2 := a * a - b * b
    (dot 4 l2Ep1 (matVec 4 Kt l2Em1) = 0 ∧
     dot 4 l2Ep1 (matVec 4 Kt l2Em2) = 0 ∧
     dot 4 l2Ep2 (matVec 4 Kt l2Em1) = 0 ∧
     dot 4 l2Ep2 (matVec 4 Kt l2Em2) = 0) ∧
    (∀ i, i < 4 →
      matVec 4 Kt l2Ep1 i = d_pp * l2Ep1 i + off_e * l2Ep2 i ∧
      matVec 4 Kt l2Ep2 i = off_e * l2Ep1 i + d_pm * l2Ep2 i) ∧
    (∀ i, i < 4 →
      matVec 4 Kt l2Em1 i = ev_o1 * l2Em1 i ∧
      matVec 4 Kt l2Em2 i = ev_o2 * l2Em2 i) ∧
    (d_pp * d_pm - off_e * off_e = (a * a - b * b) * (a * a - b * b) * g4) := by
  intro Kt g2 g4 d_pp d_pm off_e ev_o1 ev_o2
  have hK : ∀ i j, Kt i j = l2ClearedDressing g i * l2IsingKernel a b i j * l2ClearedDressing g j := fun _ _ => rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [dot, matVec, sumRange, hK, l2IsingKernel, l2ClearedDressing, l2Ep1, l2Em1]; try ring
  · simp [dot, matVec, sumRange, hK, l2IsingKernel, l2ClearedDressing, l2Ep1, l2Em2]; try ring
  · simp [dot, matVec, sumRange, hK, l2IsingKernel, l2ClearedDressing, l2Ep2, l2Em1]; try ring
  · simp [dot, matVec, sumRange, hK, l2IsingKernel, l2ClearedDressing, l2Ep2, l2Em2]; try ring
  · intro i hi
    interval_cases i <;> simp [matVec, sumRange, hK, l2IsingKernel, l2ClearedDressing, l2Ep1, l2Ep2, d_pp, d_pm, off_e, g4, g2] <;> first | (constructor <;> ring) | ring
  · intro i hi
    interval_cases i <;> simp [matVec, sumRange, hK, l2IsingKernel, l2ClearedDressing, l2Em1, l2Em2, ev_o1, ev_o2, g4, g2] <;> first | (constructor <;> ring) | ring
  · simp only [d_pp, d_pm, off_e, g4, g2]; ring
