-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.inner_convOp_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:14:50.771135+00:00
-- url     : https://prove2.me/submissions/cf5599e9-16f2-4762-897d-dbdc03be6d1d

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_e7.hex_6d.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_apply
import Theorems.hex_ff.hex_31.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convOp_ae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution (f g : Lp ℂ 2 μ) :
    ⟪convOp μ ψ f, g⟫_ℂ = ∫ x, ∫ y, (ψ (x / y) : ℂ) * (conj (f y) * g x) ∂μ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [convOp_ae μ ψ f] with x hx
  rw [RCLike.inner_apply', hx, convFun_apply, ← integral_conj, ← integral_mul_const]
  congr 1
  funext y
  simp only [map_mul, Complex.conj_ofReal]
  ring
end GroundTheory.Automorphic.CompactAbelianFourier
