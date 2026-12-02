-- Prove2me | solution 1 for GlobalTheory.GaugeSquare.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:45:10.050151+00:00
-- url     : https://prove2.me/submissions/b9d231cf-c213-4c2e-9220-1e05a4ec2846

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
import Theorems.hex_01.hex_ac.Thm_GlobalTheory_GaugeSquare_consCol_mulVec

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
namespace GlobalTheory.GaugeSquare
theorem _root_.solution {M : ℕ} {x : Fin 1 → Fin (M + 1) → E} {B : Matrix (Fin (M + 1)) (Fin M) E}
    (h : (consCol x B).det ≠ 0) (v : Fin (M + 1) → E) : ∃ (c : E) (w : Fin M → E),
    v = c • x 0 + B *ᵥ w := by
  have hu : IsUnit (consCol x B).det := isUnit_iff_ne_zero.2 h
  refine ⟨((consCol x B)⁻¹ *ᵥ v) 0, Fin.tail ((consCol x B)⁻¹ *ᵥ v), ?_⟩
  rw [← consCol_mulVec, Fin.cons_self_tail, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec]
end GlobalTheory.GaugeSquare
