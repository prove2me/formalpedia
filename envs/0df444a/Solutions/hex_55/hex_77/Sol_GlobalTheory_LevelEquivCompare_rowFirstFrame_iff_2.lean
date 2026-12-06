-- Prove2me | solution 2 for GlobalTheory.LevelEquivCompare.rowFirstFrame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:17:53.291597+00:00
-- url     : https://prove2.me/submissions/80d1b5bb-04ac-4ce7-bf1e-6bf871fea5f7

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_60.hex_93.Thm_GlobalTheory_LevelEquivCompare_match_rowOf
import Theorems.hex_1b.hex_53.Thm_GlobalTheory_LevelEquivCompare_match_omOf
import Theorems.hex_7b.hex_c7.Thm_GlobalTheory_LevelEquivCompare_tiesFirst_iff
import Theorems.hex_7b.hex_13.Thm_GlobalTheory_LevelEquivCompare_forall_equivAt_iff_of_ties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution : RowFirstFrame ↔ RowSecondFrame := by
  constructor
  · intro h D G _ _ Pl0 T0 A T _ R F i Y hY
    obtain ⟨cc, h1, h0, h2⟩ := h D G Pl0 T0 A T R F i _ _ (omOf R Y) ((tiesFirst_iff (match_omOf Y) F).2 hY)
    exact ⟨cc, h1, h0, (forall_equivAt_iff_of_ties (match_omOf Y) hY cc).1 h2⟩
  · intro h D G _ _ Pl0 T0 A T _ R F i Tp tup O hO
    have hY := (tiesFirst_iff (match_rowOf O) F).1 hO
    obtain ⟨cc, h1, h0, h2⟩ := h D G Pl0 T0 A T R F i _ hY
    exact ⟨cc, h1, h0, (forall_equivAt_iff_of_ties (match_rowOf O) hY cc).2 h2⟩
end GlobalTheory.LevelEquivCompare
