-- Prove2me | solution 1 for IxMeans.MeansTie2.rnd_le_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:55.225918+00:00
-- url     : https://prove2.me/submissions/e85094aa-3486-4aff-b304-59ac82e86a09

import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Definitions.hex_fb.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansBridge
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound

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
theorem _root_.solution {P : MeansPack Tau ι} {Lv : Leaves Tau} {pg : PgNums} (td : DefTie P Lv) (tl : LeafTie P Lv pg)
    (q : ℕ) (hq : q.Prime) : ∃ y ∈ Lv.eloc q, y + Lv.rnd P q ≤ P.e q := by
  obtain ⟨y, hy⟩ := tl.heloc q hq
  refine ⟨y, hy, ?_⟩
  rw [td.he]
  unfold Leaves.eDef
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨y, hy, le_rfl⟩)
end IxMeans.MeansTie2
