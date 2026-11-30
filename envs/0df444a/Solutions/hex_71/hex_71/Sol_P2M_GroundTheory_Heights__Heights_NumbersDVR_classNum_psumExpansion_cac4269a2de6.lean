-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_psumExpansion_cac4269a2de6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T07:26:47.24031+00:00
-- url     : https://prove2.me/submissions/3410d688-eb0d-4947-a3c0-791b171c3406

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_2f.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsCN
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_dc.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDimStrictDrop
import Definitions.hex_fa.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorsCommute
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Theorems.hex_99.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_polyVal_rename_1c775c5899c9
import Theorems.hex_79.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_geoSum_rename_6748cb29faab
import Theorems.hex_93.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_eq_polyVal_bf23e9c95722
import Theorems.hex_9c.hex_62.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_psumExpansion_217a129f2629


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type}
  [Field Ω] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω]
  {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (u v : Fin N → K → ℤ) (k : ℕ) (i : Fin N) {Q : List (K → ℤ)}
    {d : ℕ} (hQ : Q.length + k = d + 1) (W : Ideal (MRing ι O)) :
    classNum (Sum.elim u v) (psumExpansion N k i) Q W = geoVal (listNum W Q d) k (u i) (v i) := by
  cases k with
  | zero => simp [classNum, psumExpansion, geoVal, geoSum, polyVal]
  | succ m =>
    have e : psumExpansion N (m + 1) i =
        rename ![Sum.inl i, Sum.inr i] (geoSum (m + 1) (X 0) (X 1)) := by
      rw [geoSum_rename]; rfl
    have hc : (Sum.elim u v ∘ ![Sum.inl i, Sum.inr i]) = ![u i, v i] := by
      funext j
      fin_cases j <;> rfl
    rw [classNum_eq_polyVal (Q := Q) (d := d) _ (isHomogeneous_psumExpansion N (m + 1) i)
      (by omega), e, polyVal_rename, hc, geoVal]
end GroundTheory.Heights₂.Heights.NumbersDVR
