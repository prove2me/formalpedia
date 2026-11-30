-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CyclotomicLifting.finrank_cycL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:34.268232+00:00
-- url     : https://prove2.me/submissions/bd910826-2a70-46c5-9791-f86e42d9560c

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
import Theorems.hex_8e.hex_6c.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_cycL_val
import Theorems.hex_b5.hex_33.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_Ks_cycL
import Theorems.hex_ca.hex_47.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_cyclotomic_degree_max_unramified
import Theorems.hex_24.hex_36.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_finrank_eq_relfinrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CyclotomicLifting
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.CyclotomicLifting
theorem _root_.solution (K : FinExt l) : finrank ↥(K0 (cycL K)) ↥(cycL K).1 = l - 1 := by
  rw [finrank_eq_relfinrank, cycL_val, ← Ks_cycL K, cyclotomic_degree_max_unramified]
end Formalism.MainNotions.N.Ln34.CyclotomicLifting
