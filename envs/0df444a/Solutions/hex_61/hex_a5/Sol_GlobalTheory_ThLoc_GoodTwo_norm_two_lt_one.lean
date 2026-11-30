-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.norm_two_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:55.900492+00:00
-- url     : https://prove2.me/submissions/bb7d485c-f0cd-4cc5-9cdf-29c77ad7045a

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (omegaK)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution : ‖(2 : ℂ_[2])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := 2) ((2 : ℕ) : ℚ_[2])
  have h2 : (((2 : ℕ) : ℚ_[2]) : ℂ_[2]) = 2 := by
    rw [map_natCast, PadicComplex.coe_natCast]; norm_num
  rw [h2] at h
  rw [h]
  exact Padic.norm_p_lt_one
end GlobalTheory.ThLoc.GoodTwo
