-- Prove2me | solution 2 for GlobalTheory.T.inv_mem_deRhamFil_neg_of_exact_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:25:18.327116+00:00
-- url     : https://prove2.me/submissions/8c5a58c8-5b1e-471c-a022-b98a30382eef

import Mathlib
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvMemDeRhamFilNegOfExactDegree
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ba.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvMemDeRhamFilNegOfExactDegreeStatement
import Theorems.hex_a4.hex_51.Thm_GlobalTheory_FilInv_inv_mem_Fil_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (a : ℤ) (u v : P.R.BdR), u * v = 1 → u ∈ (P.PD K).Fil a → u ∉ (P.PD K).Fil (a + 1) → v ∈ (P.PD K).Fil (-a) := by
  first | exact @GlobalTheory.FilInv.inv_mem_Fil_neg | exact GlobalTheory.FilInv.inv_mem_Fil_neg | (intros; apply GlobalTheory.FilInv.inv_mem_Fil_neg <;> assumption)
end _root_.GlobalTheory.T
