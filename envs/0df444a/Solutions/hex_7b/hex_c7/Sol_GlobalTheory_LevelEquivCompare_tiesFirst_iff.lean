-- Prove2me | solution 1 for GlobalTheory.LevelEquivCompare.tiesFirst_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:54.294679+00:00
-- url     : https://prove2.me/submissions/8b4bbcd8-71b9-49da-b090-5df9d8a9a655

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_LevelEquivCompare_actLaws_congr
import Theorems.hex_a1.hex_7d.Thm_GlobalTheory_LevelEquivCompare_ties_iff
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
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} {i : Fin D.R.m}
variable [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {Tp : Type} {tup : Tp → T0}
variable {O : OMDat T.toCore R i Tp tup} {Y : RowDat T G i}
theorem solution (hM : Match O Y) (F : Face D A) : TiesFirst O F ↔ Y.Ties R F := by
  rw [ties_iff]
  have e : (fun g => (Y.lev g).1) = O.lev := funext hM
  unfold TiesFirst
  rw [e]
  refine and_congr_right fun h => ?_
  rw [actLaws_congr (lev := Y.lev) (lev' := O.lev2) h.pins.2.1.2 hM]
