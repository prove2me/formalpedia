-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.hasDerivAt_kL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:51:06.540717+00:00
-- url     : https://prove2.me/submissions/0832729f-f287-4c69-bf60-7715b37cc91c

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution (A A' : Matrix ι ι ℂ) {M : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}
    (hX : ∀ i j, HasDerivAt (fun t => M t i j) (X i j) 0) :
    HasDerivAt (fun t => kL (A * M t * A')) (kL (A * X * A')) 0 := by
  have hX' : HasDerivAt (fun t => (Matrix.of.symm (M t) : ι → ι → ℂ)) (Matrix.of.symm X) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hX i j
  have e : ∀ N : Matrix ι ι ℂ, kL (A * N * A') = ((kLL ι).comp (sand A A')) (Matrix.of.symm N) := fun _ => rfl
  simp only [e]
  exact ((kLL ι).comp (sand A A')).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hX'
end GlobalTheory.Mem.Lift.OscBound
