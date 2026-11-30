-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_M_localMult_map__4b830c4ef3b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:48.587053+00:00
-- url     : https://prove2.me/submissions/cd0000a3-3ac8-46af-b787-af30fe119434

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
import Theorems.hex_02.hex_cf.Thm_P2M_ChowFormHeightComparison__CF_A_localMult_map_32969a7ae84b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))
namespace ChowFormHeightComparison₂.CF.M
theorem _root_.solution (J : Ideal (MvPolynomial (Fin m) (𝓞 K))) (W : Ideal (MvPolynomial (Fin m) K)) [hW : W.IsPrime] :
    localMult (J.map φ) W = localMult J (W.comap φ) := by
  refine A.localMult_map φ W J (fun b => ?_) ?_
  · obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors (𝓞 K)).map CC) b
    exact ⟨a, s, fun h => hW.ne_top (W.eq_top_of_isUnit_mem h
      (IsLocalization.map_units (MvPolynomial (Fin m) K) s)), e⟩
  · rw [(RingHom.injective_iff_ker_eq_bot _).1 (map_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) K))]
    exact bot_le
end ChowFormHeightComparison₂.CF.M
