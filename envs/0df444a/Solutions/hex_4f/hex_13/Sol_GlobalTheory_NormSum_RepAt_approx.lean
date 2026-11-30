-- Prove2me | solution 1 for GlobalTheory.NormSum.RepAt.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:18:26.724102+00:00
-- url     : https://prove2.me/submissions/edeb7006-ffb3-49ca-a16f-36fa1ed1462d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Theorems.hex_48.hex_62.Thm_GlobalTheory_NormSum_RepAt_levelafC_nat
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_NormSum_RepAt_denom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f4.hex_dd.Thm_Formalism_UG_P_csGlob_approx
import Theorems.hex_4d.hex_ea.Thm_Formalism_UG_P_csGlob_intAdApprox


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepAt
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.RepAt
theorem _root_.solution (x : 𝒜) (D : ℕ) (hD : 0 < D) : ∃ y : E, ∃ o ∈ 𝒮, x = ιA y + (D : 𝒜) * o := by
  obtain ⟨m, hm, h⟩ := denom x
  obtain ⟨b, t, ht, e⟩ := csGlob_approx csGlob_intAdApprox ((m * D : ℕ) : 𝓞 F)
    (Nat.cast_ne_zero.2 (by positivity)) _ h
  refine ⟨(m : E)⁻¹ * algebraMap (𝓞 E) E b, t, ht, ?_⟩
  have h1 : ιA (m : E)⁻¹ * (m : 𝒜) = 1 := by
    rw [← map_natCast ιA, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), map_one]
  rw [levelafC_nat, Nat.cast_mul] at e
  rw [map_mul]
  linear_combination (ιA (m : E)⁻¹) * e + ((D : 𝒜) * t - x) * h1
end GlobalTheory.NormSum.RepAt
