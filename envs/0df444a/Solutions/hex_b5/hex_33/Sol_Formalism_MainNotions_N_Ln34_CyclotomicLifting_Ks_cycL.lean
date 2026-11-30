-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CyclotomicLifting.Ks_cycL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:06:40.81377+00:00
-- url     : https://prove2.me/submissions/44946fe6-d2c1-43fb-a410-c7ff36f36520

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
import Theorems.hex_2b.hex_68.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_max_unramified_le_cyclotomic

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
theorem _root_.solution (K : FinExt l) : Ks (cycL K) 1 = Ks K 1 := by
  apply le_antisymm
  · exact sup_le (inf_le_left : K0 (cycL K) ≤ (cycL K).1) le_sup_right
  · exact sup_le_sup_right (max_unramified_le_cyclotomic K) _
end Formalism.MainNotions.N.Ln34.CyclotomicLifting
