-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitRWK.intInd_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:05:14.589884+00:00
-- url     : https://prove2.me/submissions/2271b442-89b1-45ab-ae85-cb375a3c9be3

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_db.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilMaxCompactFixedVector
import Theorems.hex_28.hex_a6.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_intInd_of_mem
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_intInd_of_notMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRWK
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SphTheta.SplitRWK
theorem _root_.solution {u v : F} (hu : u ∈ 𝒪[F]) (hv : v ∈ 𝒪[F]) (huv : u * v = 1) (x : F) :
    intInd (u * x) = intInd x := by
  by_cases hx : x ∈ 𝒪[F]
  · rw [intInd_of_mem hx, intInd_of_mem (mul_mem hu hx)]
  · rw [intInd_of_notMem hx, intInd_of_notMem fun h => hx ?_]
    have := mul_mem hv h
    rwa [show v * (u * x) = x by rw [← mul_assoc, mul_comm v u, huv, one_mul]] at this
end GlobalTheory.CompanionTheory.SphTheta.SplitRWK
