-- Prove2me | solution 1 for Romaniv2026ClearRings.diag_three_isNontriviallyClear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:10:22.157343+00:00
-- url     : https://prove2.me/submissions/952ceaa8-afc9-430b-b8b9-4886351d9f60

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution {R : Type} [CommRing R] [Nontrivial R] (d₂ d₃ : R) :
    IsNontriviallyClear (!![1, 0, 0; 0, d₂, 0; 0, 0, d₃] : Matrix (Fin 3) (Fin 3) R) := by
  have hu : IsUnit (!![1, 0, 0; 0, d₂, -1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) R) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
    simp [Matrix.det_fin_three]
  have hv : IsUnit (!![1, 0, 0; 0, d₃, -1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) R) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
    simp [Matrix.det_fin_three]
  refine ⟨!![0, 0, 0; 0, 0, 1; 0, -1, d₃], !![1, 0, 0; 0, d₂, -1; 0, 1, 0], ⟨!![1, 0, 0; 0, d₃, -1; 0, 1, 0], hv, ?_⟩, ?_, ?_, hu, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro h
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 1 2) h
    simp at this
  · intro h
    obtain ⟨w, hw⟩ := (Matrix.isUnit_iff_isUnit_det _).1 h |>.exists_right_inv
    simp [Matrix.det_fin_three] at hw
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
