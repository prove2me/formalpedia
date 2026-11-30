-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.dataB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:44:17.48061+00:00
-- url     : https://prove2.me/submissions/7a064387-daef-42a0-84b6-fb1e168b2a1a

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_8d.hex_b8.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_sizes_clause_seventeen
import Theorems.hex_74.hex_0f.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_cloud
import Theorems.hex_df.hex_5c.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_top
import Theorems.hex_5d.hex_4b.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_sizes_clause_thirteen
import Theorems.hex_e3.hex_55.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_sizes_clause_fourteen
import Theorems.hex_c0.hex_75.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_sizes_clause_fifteen
import Theorems.hex_10.hex_cb.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_sizes_clause_sixteen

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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    StandardLattice.DataB D L.sc (max 5 (P.CYL + 1)) ((D.s.Del : ℚ) : ℝ) (fun j ρ => wj D (j + 1) ρ) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := sizes_clause_seventeen L P S hx
  obtain ⟨c8, c9, c10, c12⟩ := db_cloud L P
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, db_top L S hx, c12, sizes_clause_thirteen L S hx, sizes_clause_fourteen,
    sizes_clause_fifteen L S hx, sizes_clause_sixteen L P S hx _ (le_trans (by norm_num) (le_max_left _ _))⟩
end Formalism.MainNotions.GlobalTheoryTheory.JDB
