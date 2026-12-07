-- Prove2me | solution 2 for DedekindZeta.measurable_mul_right_mixedSpace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:03.66076+00:00
-- url     : https://prove2.me/submissions/305ff21b-062a-4e39-ac05-e121e70e1684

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
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
