-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ProdRestrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:41.51149+00:00
-- url     : https://prove2.me/submissions/29472cb7-5607-42fd-899f-8ba4f8b5f892

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false
theorem solution
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (Set.univ : Set (NNReal × E)) = mu := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
