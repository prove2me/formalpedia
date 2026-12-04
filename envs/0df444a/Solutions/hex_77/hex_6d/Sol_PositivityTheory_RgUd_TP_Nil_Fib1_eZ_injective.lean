-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib1.eZ_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:31:31.984709+00:00
-- url     : https://prove2.me/submissions/c826a97a-65e6-414b-a123-0f0a0392f8a5

import Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLocallyConstantSupport
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousLinearMat
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
namespace PositivityTheory.RgUd.TP.Nil.Fib1
theorem _root_.solution : Function.Injective (eZ Z) := by
  intro a b h
  exact (bZ Z).equivFun.symm.injective (Subtype.val_injective h)
end PositivityTheory.RgUd.TP.Nil.Fib1
