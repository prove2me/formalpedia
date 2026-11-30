-- Prove2me | solution 1 for GlobalTheory.T.exists_rescaled_lattice_prodDerivWeierstrassP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:22:35.591116+00:00
-- url     : https://prove2.me/submissions/85e010f7-29eb-4ad9-90dc-8a6f7c771f11

import Mathlib
import Definitions.hex_61.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLatticeProdDerivWeierstrassPMem
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_81.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLatticeProdDerivWeierstrassPMemStatement
import Theorems.hex_12.hex_2b.Thm_GlobalTheory_CMModel_exists_datum_sqProd_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : IntermediateField ℚ ℂ) (L : PeriodPair) (t : ℂ), p.Prime → p % 4 = 3 → 3 < p → Datum p F L t → ∃ (L' : PeriodPair) (t' : ℂ), Datum p F L' t' ∧ (latticeCurve L').j = (latticeCurve L).j ∧ sqProd p L' t' ∈ F := by
  first | exact @GlobalTheory.CMModel.exists_datum_sqProd_mem | exact GlobalTheory.CMModel.exists_datum_sqProd_mem | (intros; apply GlobalTheory.CMModel.exists_datum_sqProd_mem <;> assumption)
end _root_.GlobalTheory.T
