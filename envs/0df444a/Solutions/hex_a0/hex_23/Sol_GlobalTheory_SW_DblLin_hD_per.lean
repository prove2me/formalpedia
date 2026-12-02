-- Prove2me | solution 1 for GlobalTheory.SW.DblLin.hD_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:19:05.603827+00:00
-- url     : https://prove2.me/submissions/f778ad5d-f15f-4edc-8764-68aa1e4a0d34

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianHeisenbergOperatorLawsStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenberg
import Theorems.hex_04.hex_e5.Thm_GlobalTheory_SW_DblLin_two_I_imH
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblLin
variable {N : ℕ} (Z W : Matrix (Fin N) (Fin N) ℂ)
namespace GlobalTheory.SW.DblLin
theorem _root_.solution (h1 : W * imH Z = 1) (u u' d b : Fin N → ℂ) :
    hD W u u' (star b + Z *ᵥ star d) (b + d ᵥ* Z) =
      (b + d ᵥ* Z) ⬝ᵥ W *ᵥ u + u' ⬝ᵥ W *ᵥ (star b + Z *ᵥ star d) -
        2 * I * (d ⬝ᵥ u + u' ⬝ᵥ star d) := by
  have h2 : imH Z * W = 1 := mul_eq_one_comm.1 h1
  have e1 : star (star b + Z *ᵥ star d) = (b + d ᵥ* Z) - (2 * I) • (d ᵥ* imH Z) := by
    rw [← vecMul_smul, two_I_imH, vecMul_sub, star_add, star_star, star_mulVec, star_star]
    abel
  have e2 : star (b + d ᵥ* Z) = (star b + Z *ᵥ star d) - (2 * I) • (imH Z *ᵥ star d) := by
    rw [← smul_mulVec, two_I_imH, sub_mulVec, star_add, star_vecMul]
    abel
  rw [hD, e1, e2, mulVec_sub, mulVec_smul, mulVec_mulVec, h1, one_mulVec, sub_dotProduct,
    smul_dotProduct, dotProduct_mulVec (d ᵥ* imH Z), vecMul_vecMul, h2, vecMul_one,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring
end GlobalTheory.SW.DblLin
