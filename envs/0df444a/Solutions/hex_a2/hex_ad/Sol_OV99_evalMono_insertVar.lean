-- Prove2me | solution 1 for OV99.evalMono_insertVar
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:54:43.186613+00:00
-- url     : https://prove2.me/submissions/e2daa94a-b7c5-447a-9013-2a9674fc32dd

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (k : Nat) (m : Mono) :
    evalMono env (insertVar k m) = env k * evalMono env m := by
  induction m with
  | nil => simp [insertVar, evalMono]
  | cons h t ih =>
    simp only [insertVar]
    split
    · rfl
    · simp only [evalMono, ih]
      rw [← Int.mul_assoc, Int.mul_comm (env h) (env k), Int.mul_assoc]
