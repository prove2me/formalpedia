-- Prove2me | solution 1 for GlobalTheory.EnvShape.cc_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:24:54.505014+00:00
-- url     : https://prove2.me/submissions/4c2d05d2-1dfc-4389-95c2-3ec1bc9cd044

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_bb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MvPolynomialDeltaSupportedLinearModPrimeStatement
import Definitions.hex_cc.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingStructureDeltaFrobeniusCommStatement
import Definitions.hex_39.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticEnvelopeRelationTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.EnvShape
variable {l : ℕ} [hl : Fact l.Prime] {A : Type} [CommRing A]
omit hl
namespace GlobalTheory.EnvShape
theorem _root_.solution {R : Type} [CommRing R] [Algebra A R] (S : Subalgebra A R) {x y : R} (hx : x ∈ S)
    (hy : y ∈ S) : cc l x y ∈ S := by
  unfold cc
  exact Subalgebra.sum_mem _ fun k _ => S.mul_mem (S.mul_mem (natCast_mem S _) (S.pow_mem hx _)) (S.pow_mem hy _)
end GlobalTheory.EnvShape
