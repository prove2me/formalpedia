-- Prove2me | solution 1 for MultStretchAPASP.Weighted.observation_4_1
-- status  : ACCEPTED   (disprove)
-- author  : @axhoover
-- created : 2026-12-06T15:40:17.517312+00:00
-- url     : https://prove2.me/submissions/0f31c2ca-a168-4806-bb13-333d61731097

import Mathlib
import Definitions.hex_3f.hex_0f.Def_MultStretchAPASP_Weighted_Graph
import Definitions.hex_e3.hex_63.Def_MultStretchAPASP_Weighted_MinPlus
import Definitions.hex_31.hex_27.Def_MultStretchAPASP_Weighted_Alg10

set_option autoImplicit false

open scoped ENNReal

open MultStretchAPASP.Weighted in
/-- Disproof of Observation 4.1 as formalized: one edge `{0,1}` of weight 1, `d ≡ ∞`, `S = {0}`. -/
theorem solution : ¬ (∀ {n : ℕ} (H : WMat n) (_hH : IsWGraph H) (S : Finset (Fin n))
    (d : Table n) (_hd : ∀ x y : Fin n, d x y = d y x) (u v : Fin n) (_huv : u ∈ S ∨ v ∈ S),
    alg5 H S d u v = min (d u v) (⨅ x : Fin n, d u x + dist H x v)) := by
  intro h
  let H : WMat 2 := fun x y => if x = y then ⊤ else 1
  let d : Table 2 := fun _ _ => ⊤
  have hH : IsWGraph H := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [H]; split_ifs <;> simp_all [eq_comm]
    · simp [H]
  have key := h H hH {0} d (fun _ _ => rfl) 0 1 (Or.inl (Finset.mem_singleton_self 0))
  -- right-hand side is ⊤
  have hR : min (d 0 1) (⨅ x : Fin 2, d 0 x + dist H x 1) = ⊤ := by
    simp [d]
  -- left-hand side is at most 1
  have hS : starAug H d 0 = H := by
    funext x y; simp [starAug, d]
  have hdist : MultStretchAPASP.Weighted.dist H 0 1 ≤ 1 := by
    unfold MultStretchAPASP.Weighted.dist
    refine iInf₂_le_of_le [0, 1] ⟨rfl, rfl⟩ ?_
    simp [walkWt, H]
  have hL : alg5 H {0} d 0 1 ≤ 1 := by
    unfold alg5
    refine min_le_of_right_le (min_le_of_left_le ?_)
    simp only [Finset.mem_singleton, if_true]
    rw [hS]; exact hdist
  rw [key, hR] at hL
  exact absurd hL (by simp)
