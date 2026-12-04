-- Prove2me | solution 1 for IxMeans.MeansTie2.ties_and_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:49:19.640708+00:00
-- url     : https://prove2.me/submissions/7d2ff127-771b-4314-8d88-327363f462c7

import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Definitions.hex_fb.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansBridge
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Theorems.hex_78.hex_0f.Thm_IxMeans_MeansTie2_tie_tiedPack
import Theorems.hex_ee.hex_e1.Thm_IxMeans_MeansTie2_page_tiedPack
import Theorems.hex_32.hex_72.Thm_IxMeans_MeansTie2_leaf_tiedPack
import Theorems.hex_f0.hex_11.Thm_IxMeans_MeansTie2_rows_tiedPack

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.IndefR.Obj
open IxMeans IxMeans.MeansTie2
open IxMeans IxMeans.MeansTie
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {Tau ι : Type} [Fintype Tau] [Fintype ι]
namespace IxMeans.MeansTie2
theorem _root_.solution :
    DefTie tiedPack baseLeaves2 ∧ PackPage 0 tiedPack basePg ∧ LeafTie tiedPack baseLeaves2 basePg ∧ Rows tiedPack :=
  ⟨tie_tiedPack, page_tiedPack, leaf_tiedPack, rows_tiedPack⟩
end IxMeans.MeansTie2
