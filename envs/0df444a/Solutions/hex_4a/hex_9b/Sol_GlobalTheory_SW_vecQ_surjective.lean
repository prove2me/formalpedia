-- Prove2me | solution 1 for GlobalTheory.SW.vecQ_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:17:40.231732+00:00
-- url     : https://prove2.me/submissions/1d5fd608-0197-4492-b974-f396825f1391

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_42.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLawsStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Theorems.hex_41.hex_49.Thm_GlobalTheory_SW_vecQ_smul
import Theorems.hex_9a.hex_34.Thm_GlobalTheory_SW_vecQ_intCast
import Theorems.hex_bd.hex_53.Thm_GlobalTheory_IntegralMultiples_exists_int_smul_mem
import Theorems.hex_4d.hex_34.Thm_GlobalTheory_LatFin_exists_int_smul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (X : Data E r)
  (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW
theorem _root_.solution : Function.Surjective (vecQ X bas) := by
  intro v
  obtain ⟨k, hk, hv⟩ := GlobalTheory.LatFin.exists_int_smul_mem X.Λ X.Λ_span v
  refine ⟨(k : ℚ)⁻¹ • fun j => (bas.symm ⟨_, hv⟩ j : ℚ), ?_⟩
  rw [vecQ_smul, vecQ_intCast, LinearEquiv.apply_symm_apply]
  change (k : ℚ)⁻¹ • k • v = v
  rw [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (Int.cast_ne_zero.2 hk)]
end GlobalTheory.SW
