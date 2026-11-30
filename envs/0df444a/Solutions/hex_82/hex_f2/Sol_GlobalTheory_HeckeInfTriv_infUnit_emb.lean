-- Prove2me | solution 1 for GlobalTheory.HeckeInfTriv.infUnit_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:39:24.271939+00:00
-- url     : https://prove2.me/submissions/d9948c85-f45e-4779-b14e-aa7c7ef4f3df

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharConstOnTranslatesTrivialStatement
import Definitions.hex_47.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsResidueClassNearRealEmbeddingsStatement
import Definitions.hex_fe.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueDegreeOneOfLinearMemStatement
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorizationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticExistsIntegralGeneratorCommonDenominatoStatement
import Definitions.hex_4f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfinitePlaceEqOfEmbeddingCompAlgebraMapEqStatement
import Definitions.hex_40.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImEmbeddingNeZeroOfNotMemRangeOfTotallyRealQuadrStatement
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharInfTrivialOfTrivAtDegOne
import Theorems.hex_1b.hex_0c.Thm_GlobalTheory_HeckeInfTriv_real_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit NumberField.mixedEmbedding
open GlobalTheory GlobalTheory.HeckeInfTriv
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
namespace GlobalTheory.HeckeInfTriv
theorem _root_.solution (k : Eˣ) :
    infUnit E (fun w => Units.map w.1.embedding.toMonoidHom k) = infPart E (diagUnits E k) := by
  apply Units.ext
  change (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm ((fun _ => 1), fun w => w.1.embedding (k : E)) =
    algebraMap E (InfiniteAdeleRing E) (k : E)
  rw [RingEquiv.symm_apply_eq, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  exact Prod.ext (real_eq E _ _) (funext fun w => (mixedEmbedding_apply_isComplex E (k : E) w).symm)
end GlobalTheory.HeckeInfTriv
