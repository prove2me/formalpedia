-- Prove2me | solution 2 for GlobalTheory.T.exists_ainf_unit_frobenius_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:43.717061+00:00
-- url     : https://prove2.me/submissions/84bbc42d-1356-49ce-ae18-feb6e1e06e29

import Mathlib
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfUnitFrobeniusEqMul
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfUnitFrobeniusEqMulStatement
import Theorems.hex_8a.hex_49.Thm_GlobalTheory_Per_frobenius_eq_mul_solvable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ω : (Ainf l)ˣ), ∃ η : (Ainf l)ˣ, WittVector.frobenius (η : Ainf l) = ω * η := by
  first | exact @GlobalTheory.Per.frobenius_eq_mul_solvable | exact GlobalTheory.Per.frobenius_eq_mul_solvable | (intros; apply GlobalTheory.Per.frobenius_eq_mul_solvable <;> assumption)
end _root_.GlobalTheory.T
