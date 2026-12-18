-- Prove2me | solution 1 for GlobalTheory.CobModP.constantCoeff_formalGroupLawCoboundaryOne_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:21:12.471172+00:00
-- url     : https://prove2.me/submissions/01bc5357-eab1-4807-8023-784d9655829a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_03.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesLiftQuotient
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfPullbackNmulCoboundaryStatement
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCoboundarySwapPullbackCommuteStatement
import Definitions.hex_79.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapNatMultipleStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalChartQuotientByIdealWithPrimePowStatement
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupCocycleCoboundaryModPrime
import Theorems.hex_8d.hex_25.Thm_P2M_GlobalTheory_CobModP_constantCoeff_subst_of_zero__88dfa4e8138c
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.CobModP
namespace GlobalTheory.CobModP
theorem _root_.solution {R : Type} [CommRing R] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (h : ∀ i, constantCoeff (μ i) = 0)
    (f : MvPowerSeries (Fin d) R) : constantCoeff (cob1 μ f) = -constantCoeff f := by
  unfold cob1 inL inR
  rw [map_sub, map_sub, constantCoeff_subst_of_zero' h,
    constantCoeff_subst_of_zero' (fun _ => constantCoeff_X _),
    constantCoeff_subst_of_zero' (fun _ => constantCoeff_X _)]
  ring
end GlobalTheory.CobModP
