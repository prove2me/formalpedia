-- Prove2me | solution 2 for GlobalTheory.T.wachLatticesExistAllLayers_of_bhattScholze
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:33.580517+00:00
-- url     : https://prove2.me/submissions/6488256f-b8bd-4977-887c-541f5dce927d

import Mathlib
import Definitions.hex_4e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticesExistAllLayersOfBhattScholze
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticesExistAllLayersOfBhattScholzeStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_cc.hex_51.Thm_GlobalTheory_HWL_Rational_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_PermutationExistence_main
import Theorems.hex_f9.hex_eb.Thm_GlobalTheory_PrismS_IoDescent_main
import Theorems.hex_1f.hex_3c.Thm_GlobalTheory_PrismS_Poly_main
import Theorems.hex_d5.hex_a3.Thm_GlobalTheory_Prism_LocalValue_main
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_59.hex_57.Thm_GlobalTheory_WachLattice_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BhattScholzeCrystallineLattices → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → WachEx AI := by
  first | exact @GlobalTheory.WachLattice.main | exact GlobalTheory.WachLattice.main | (intros; apply GlobalTheory.WachLattice.main <;> assumption)
end _root_.GlobalTheory.T
