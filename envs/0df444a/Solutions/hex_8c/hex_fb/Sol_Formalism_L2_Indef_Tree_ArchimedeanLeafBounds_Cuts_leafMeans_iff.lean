-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts.leafMeans_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:12:16.309828+00:00
-- url     : https://prove2.me/submissions/af460755-99ee-4e58-842a-143cb951ce39

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_b3.hex_18.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.IndefR.Obj
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.ArchimedeanLeafBounds Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
theorem _root_.solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat)
    (hd : NeZero D.host.d) (Ca Cb : ℝ) (j : Fin D.R.m) :
    LeafMeans Ca Cb (faceLiftFactor R F I J hd j) ↔
      SlopeMeansBounds (J.X j) (J.sl j) (faceLiftFactor R F I J hd j).T (faceLiftPage R F I J hd).LL0 (faceLiftFactor R F I J hd j).U (J.E0 j) (J.cc j) (J.Qcc j) Ca Cb := Iff.rfl
end Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
