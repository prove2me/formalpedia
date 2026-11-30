-- Prove2me | solution 1 for GlobalTheory.GaugeEx.BasisX.qR_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:32:27.399576+00:00
-- url     : https://prove2.me/submissions/fe311299-f36e-4e60-9a04-f554ec2964a0

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_de.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitudeStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureSmulFactorsEqSmulStatement
import Definitions.hex_30.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActioStatement
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasis
import Theorems.hex_d4.hex_99.Thm_GlobalTheory_GaugeEx_BasisX_sigR_inclR
import Theorems.hex_e6.hex_e2.Thm_GlobalTheory_GaugeEx_BasisX_hform_mulVec
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.BasisX
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.GaugeEx.BasisX
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M : ℕ}
    (J P : Matrix (Fin M) (Fin M) E) (z : Fin M → R ⊗[F] E) :
    qR R σ J ((P.map (inclR R)).mulVec z) = qR R σ (Formalism.UG.cT (σ : E →+* E) P * J * P) z := by
  have h : JR R (Formalism.UG.cT (σ : E →+* E) P * J * P) =
      Formalism.UG.cT (sigR R σ) (P.map (inclR R)) * JR R J * P.map (inclR R) := by
    unfold JR
    rw [Matrix.map_mul, Matrix.map_mul]
    have hc : (Formalism.UG.cT (σ : E →+* E) P).map (inclR (F := F) R) =
        Formalism.UG.cT (sigR R σ) (P.map (inclR R)) := by
      ext i j
      exact (sigR_inclR R σ _).symm
    rw [hc]
  unfold qR hR
  rw [hform_mulVec, h]
end GlobalTheory.GaugeEx.BasisX
