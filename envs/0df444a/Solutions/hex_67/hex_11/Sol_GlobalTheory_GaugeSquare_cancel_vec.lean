-- Prove2me | solution 1 for GlobalTheory.GaugeSquare.cancel_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:43:23.394286+00:00
-- url     : https://prove2.me/submissions/5ae4d029-f0f8-49a6-839f-38bde0303aa3

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.GaugeSquare
theorem _root_.solution {M N : ℕ} {B : Matrix (Fin M) (Fin N) E} {L : Matrix (Fin N) (Fin M) E}
    (hL : L * B = 1) {P Q : Fin N → R ⊗[F] E}
    (h : B.map (inclR (F := F) R) *ᵥ P = B.map (inclR (F := F) R) *ᵥ Q) : P = Q := by
  have e : L.map (inclR (F := F) R) * B.map (inclR (F := F) R) = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← Matrix.one_mulVec P, ← Matrix.one_mulVec Q, ← e, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_mulVec]
end GlobalTheory.GaugeSquare
