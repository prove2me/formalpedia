-- Prove2me | solution 3 for DedekindZeta.measurable_mul_right_mixedSpace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:51.837713+00:00
-- url     : https://prove2.me/submissions/9747a6ac-a934-4c0f-a3cf-782ce3c91427

import Mathlib
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
import Definitions.hex_08.hex_b6.Def_DedekindZeta_Statements
set_option autoImplicit true
open NumberField NumberField.InfinitePlace IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open Filter Finset Asymptotics Topology
open scoped Real nonZeroDivisors
open DedekindZeta
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
open scoped NNReal ENNReal
open MeasureTheory NumberField.mixedEmbedding
theorem solution (c : mixedEmbedding.mixedSpace K) :
    Measurable (fun x : mixedEmbedding.mixedSpace K => x * c) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mixedEmbedding.mixedSpace; first | fun_prop | continuity | measurability | simp_all | aesop)
