-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.sizes_clause_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:44.956493+00:00
-- url     : https://prove2.me/submissions/72653ce8-ef9a-4b65-9f0c-6d783496754d

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_9c.hex_7b.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_w
import Theorems.hex_3e.hex_e4.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_xeta
import Theorems.hex_ab.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_win
import Theorems.hex_35.hex_0c.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_be
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    ∀ ρ j, j < D.R.m → 0 < wj D (j + 1) ρ ∧ StandardLattice.bN D ρ j < wj D (j + 1) ρ ∧
      |wj D (j + 1) ρ - StandardLattice.bN D ρ j| ≤ StandardLattice.bN D ρ j / L.sc.x := by
  intro ρ j hj
  obtain ⟨hw0, hwb⟩ := db_w L
  obtain ⟨a1, a2⟩ := db_win L S hx ρ j hj
  obtain ⟨b1, b2⟩ := db_be L ρ j hj
  have hxη := db_xeta L S hx
  have hη := L.etaSz_pos
  have hx0 : 0 < L.sc.x := by linarith
  refine ⟨by linarith, b1, ?_⟩
  rw [abs_of_pos (by linarith), le_div_iff₀ hx0]
  have h1 : (wj D (j + 1) ρ - StandardLattice.bN D ρ j) * L.sc.x ≤ L.etaSz * L.sc.x :=
    mul_le_mul_of_nonneg_right b2 hx0.le
  nlinarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
