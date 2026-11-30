-- Prove2me | solution 1 for GlobalTheory.HeckeInfTriv.infUnit_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:07:00.096535+00:00
-- url     : https://prove2.me/submissions/bd6400df-38ab-4a00-8e48-a97609a586d6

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
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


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
theorem _root_.solution (u : (InfiniteAdeleRing E)ˣ) : ∃ z, infUnit E z = u := by
  refine ⟨fun w => Units.map (((Pi.evalRingHom _ w).comp (RingHom.snd _ _)).comp
    (InfiniteAdeleRing.ringEquiv_mixedSpace E).toRingHom).toMonoidHom u, ?_⟩
  apply Units.ext
  change (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm ((fun _ => 1),
    fun w => (InfiniteAdeleRing.ringEquiv_mixedSpace E (u : InfiniteAdeleRing E)).2 w) = u
  rw [RingEquiv.symm_apply_eq]
  exact Prod.ext (real_eq E _ _) rfl
end GlobalTheory.HeckeInfTriv
