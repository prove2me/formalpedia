-- Prove2me | solution 3 for GroundTheory.Automorphic.CompactAbelianFourier.convFun_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.287676+00:00
-- url     : https://prove2.me/submissions/ff402494-a524-4923-a792-5ab08ed049f5

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))
theorem solution (f : Lp ℂ 2 μ) (x : C) : convFun μ ψ f x = ⟪row μ ψ x, f⟫_ℂ := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
