-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.ofCoord_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:08:56.58062+00:00
-- url     : https://prove2.me/submissions/aac2c98f-163f-49ed-bb7b-866552841fe3

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution : ofCoord (0 : BIdx K → ℝ) = 0 := by
  have := ofCoord_add (K := K) 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this
end GroundTheory.Automorphic.FourierWhittaker
