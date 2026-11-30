-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.dataA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:05.508907+00:00
-- url     : https://prove2.me/submissions/6c9078c7-7d18-466e-ab16-9edb34e759bf

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_00.hex_86.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of
import Theorems.hex_b9.hex_53.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataB_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : (44 : ℝ) ^ 4 ≤ L.sc.x) :
    StandardLattice.DataA D L.sc (max 5 (P.CYL + 1)) (max 5 (P.CYL + 1)) ((D.s.Del : ℚ) : ℝ) (fun j ρ => wj D (j + 1) ρ) :=
  ⟨dataB_of L P S (le_trans (by norm_num) hx), rowsA_of L P S hx⟩
end Formalism.MainNotions.GlobalTheoryTheory.JDB
