-- Prove2me | solution 1 for GlobalTheory.LevelEquivCompare.ties_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:41.575268+00:00
-- url     : https://prove2.me/submissions/d9ec8dd9-6c11-4c26-a95a-c5c853cd93aa

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_37.hex_4f.Thm_GlobalTheory_FieldBC_actLev_and_actBC
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_FieldBC_actLev_of_le
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_SecFieldChange_cuspBC_holds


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
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (Y : RowDat T G i) (R : RealDat D A Ks)
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution (F : Face D A) : Y.Ties R F ↔
    LawsJ T ∧ R.Char F ∧ VStd D i ∧ T.chiW ((i : ℕ) + 1) T.σ₀ = R.mu0 ((i : ℕ) + 1) ∧
      IsModelBaseFrameFamily (R.MW i (sg0 D A)) (rank_Wc i) (T.x₀ ((i : ℕ) + 1) T.σ₀) ∧ T.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal ∧
      LevIs R i (iotaW T i) T.Q.l.M (Mfr T.Q.l) (fun g => (Y.lev g).1) ∧ ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) T.Q.c Y.lev :=
  ⟨fun h => ⟨h.laws, h.char, h.std, h.chi, h.base, h.half, h.lev, h.act⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, actLev_of_le Y.hle _ h8,
      GlobalTheory.SecFieldChange.cuspBC_holds Y.hle _, (actLev_and_actBC D _ _ _ _ _ _ Y.hle G _ h8).2⟩⟩
end GlobalTheory.LevelEquivCompare
