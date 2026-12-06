-- Prove2me | solution 2 for PositivityTheory.RgGu.NR.redCl_ofC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:30:51.738388+00:00
-- url     : https://prove2.me/submissions/5cb1fa35-7edc-4658-a552-5d177d6c04f7

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6b.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_HasFiniteLengthJacSub
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_30.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_RhoNuRhoOfC
import Theorems.hex_53.hex_29.Thm_CompanionTheory_RgGu_NR_redCl_ofC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.Published
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open RedC
set_option maxHeartbeats 800000
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (h1 : SomeRed k) (h2 : CuspUnit k) (h3 : GlobalTheory.BZSeg.CuspPairIrr k) : RedCl k := by
  first
  | exact (CompanionTheory.RgGu.NR.redCl_ofC k h1 h2 h3)
  | (intros; exact (CompanionTheory.RgGu.NR.redCl_ofC k h1 h2 h3))
  | (apply CompanionTheory.RgGu.NR.redCl_ofC <;> first | assumption | infer_instance)
