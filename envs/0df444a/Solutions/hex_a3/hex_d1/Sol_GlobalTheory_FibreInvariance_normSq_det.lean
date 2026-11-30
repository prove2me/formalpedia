-- Prove2me | solution 1 for GlobalTheory.FibreInvariance.normSq_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:04:12.091726+00:00
-- url     : https://prove2.me/submissions/84f9a388-4d37-4993-bca1-1a033064bf87

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_2c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariant
import Theorems.hex_1e.hex_18.Thm_GlobalTheory_UpqTopology_jpq_sq
import Theorems.hex_cb.hex_31.Thm_GlobalTheory_UpqTopology_mat_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.FibreInvariance
variable {P Q : ℕ}
namespace GlobalTheory.FibreInvariance
theorem _root_.solution (g : UpqT P Q) : Complex.normSq (UpqT.mat g).det = 1 := by
  have h := congrArg Matrix.det (GlobalTheory.UpqTopology.mat_unitary g)
  have hJ : (Formalism.UG.Jpq P Q).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (GlobalTheory.UpqTopology.jpq_sq (P := P) (Q := Q))
    rw [det_mul, h0, zero_mul, det_one] at h1
    exact zero_ne_one h1
  rw [det_mul, det_mul, det_conjTranspose] at h
  have h2 : star (UpqT.mat g).det * (UpqT.mat g).det = 1 := by
    apply mul_right_cancel₀ hJ
    linear_combination h
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, h2, Complex.ofReal_one]
end GlobalTheory.FibreInvariance
