-- Prove2me | solution 1 for GlobalTheory.LeastVar.continuous_opN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:23.599321+00:00
-- url     : https://prove2.me/submissions/fdce041b-b52f-44fd-a730-ee53cc79fed4

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.LeastVar
namespace GlobalTheory.LeastVar
theorem _root_.solution {n : ℕ} : Continuous (fun g : Matrix (Fin n) (Fin n) ℂ => opN g) := by
  have h : Continuous (fun g : Matrix (Fin n) (Fin n) ℂ =>
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin g)) :=
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.toContinuousLinearMap :
          (EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ]
            (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))).toLinearMap ∘ₗ
        (Matrix.toEuclideanLin : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).toLinearMap)
  exact continuous_norm.comp h
end GlobalTheory.LeastVar
