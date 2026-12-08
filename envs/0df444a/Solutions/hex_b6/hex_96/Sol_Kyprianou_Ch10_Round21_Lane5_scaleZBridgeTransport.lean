-- Prove2me | solution 1 for Kyprianou.Ch10.Round21.Lane5.scaleZBridgeTransport
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T03:34:33.251486+00:00
-- url     : https://prove2.me/submissions/81e813bb-b9ab-4d39-9e9b-17da0ec666a7

import Definitions.hex_f7.hex_b1.Def_Kyprianou_Ch10_ScaleZBridge
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

theorem solution
    (q : Kyprianou.Ch10.Time) (W : Kyprianou.Ch10.Time → ℝ)
    (hWcont : Continuous W) (hWnn : ∀ x, 0 ≤ W x) :
    (∀ x, 1 ≤ Kyprianou.Ch10.StageD.scaleZ q W x) ∧
      Continuous (fun x : Kyprianou.Ch10.Time => Kyprianou.Ch10.StageD.scaleZ q W x) := by
  -- The extended scale function inherits nonnegativity from `W`.
  have hW9nn : ∀ u ≥ 0, 0 ≤ Kyprianou.Ch10.Round21.Lane5.extendScaleW W u := by
    intro u hu
    unfold Kyprianou.Ch10.Round21.Lane5.extendScaleW
    rw [dif_pos hu]
    exact hWnn ⟨u, hu⟩
  -- ... and continuity on the nonnegative half-line, where it is `W ∘ (↑)`.
  have hW9cont : ContinuousOn (Kyprianou.Ch10.Round21.Lane5.extendScaleW W) (Set.Ici 0) := by
    have hcomp : Continuous (fun y : ℝ => W ⟨max y 0, le_max_right y 0⟩) :=
      hWcont.comp
        ((continuous_id.max continuous_const).subtype_mk (fun y => le_max_right y 0))
    apply ContinuousOn.congr hcomp.continuousOn
    intro y hy
    show Kyprianou.Ch10.Round21.Lane5.extendScaleW W y = W ⟨max y 0, le_max_right y 0⟩
    have hy0 : (0 : ℝ) ≤ y := Set.mem_Ici.mp hy
    have h2 : Kyprianou.Ch10.Round21.Lane5.extendScaleW W y = W ⟨y, hy0⟩ := dif_pos hy0
    have h3 : (⟨y, hy0⟩ : Kyprianou.Ch10.Time) = ⟨max y 0, le_max_right y 0⟩ :=
      NNReal.eq (by simp [max_eq_left hy0])
    rw [h2, h3]
  have hq : (0 : ℝ) ≤ (q : ℝ) := q.2
  obtain ⟨hcont9, _, hge9⟩ :=
    Kyprianou.Ch09.B1.sourceRussianScaleZBasicV1 (q : ℝ)
      (Kyprianou.Ch10.Round21.Lane5.extendScaleW W) hq hW9cont hW9nn
  constructor
  · intro x
    have h := hge9 (x : ℝ)
    rwa [← Kyprianou.Ch10.Round21.Lane5.scaleZ_bridge q W x] at h
  · have hfun : (fun x : Kyprianou.Ch10.Time => Kyprianou.Ch10.StageD.scaleZ q W x) =
        (Kyprianou.Ch09.B1.scaleZ (q : ℝ)
          (Kyprianou.Ch10.Round21.Lane5.extendScaleW W)) ∘
            (fun x : Kyprianou.Ch10.Time => (x : ℝ)) := by
      funext x
      simp [Function.comp_apply, Kyprianou.Ch10.Round21.Lane5.scaleZ_bridge q W x]
    rw [hfun]
    exact hcont9.comp NNReal.continuous_coe
