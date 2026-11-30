-- Prove2me | solution 1 for GlobalTheory.HermTools.nrm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:39.257184+00:00
-- url     : https://prove2.me/submissions/8c8b7736-f944-4166-bb9b-d8116a02fe64

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermTools
open ReciprocityTheory.GeometryOfNumbersTheory Matrix NumberField
open scoped ComplexOrder ComplexConjugate
variable {K E : Type*} [Field K] [Field E] {V V' : Type*} [AddCommGroup V] [Module K V]
variable (h : HermFam K V) (σ : K →+* ℂ) {ι : Type*} [Fintype ι]
namespace GlobalTheory.HermTools
theorem _root_.solution {x : V} (hx : x ≠ 0) : 0 < h.nrm σ x := by
  have := (h.posDef σ 1 ![x] (by simpa using hx)).diag_pos (i := 0)
  exact Real.sqrt_pos.2 (Complex.pos_iff.1 this).1
end GlobalTheory.HermTools
