-- Prove2me | solution 1 for GlobalTheory.IntAdeleComplete.exists_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:59:06.023063+00:00
-- url     : https://prove2.me/submissions/1eeb4660-1a83-45ac-94d0-974e884c11fb

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Theorems.hex_98.hex_30.Thm_Formalism_UG_P_levelaf_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IntAdeleComplete
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E]
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)
namespace GlobalTheory.IntAdeleComplete
theorem _root_.solution {s : E ⊗[ℚ] 𝔸} (hs : s ∈ 𝒮) :
    ∃ r : Fin (Module.finrank ℤ (𝓞 E)) → 𝔸, (∀ j, r j ∈ intAd ℚ) ∧ s = comb r :=
  levelaf_decomp (fun j => Module.finBasis ℤ (𝓞 E) j) (Module.finBasis ℤ (𝓞 E)).span_eq hs
end GlobalTheory.IntAdeleComplete
