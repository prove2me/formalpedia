-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.stmt_singular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:22.657881+00:00
-- url     : https://prove2.me/submissions/6fdbf46f-5292-4886-8036-befc773c9e90

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Theorems.hex_71.hex_63.Thm_Formalism_MainNotions_PGAL_stmtD
import Theorems.hex_1d.hex_56.Thm_Formalism_MainNotions_PGAL_stmtDlog
import Theorems.hex_ea.hex_9e.Thm_Formalism_MainNotions_PGAL_stmtConj
import Theorems.hex_05.hex_75.Thm_Formalism_MainNotions_PGAL_log_singular_value_bound_scaled
import Theorems.hex_30.hex_d9.Thm_Formalism_MainNotions_PGAL_conjugation_norm_invariance_holds
import Theorems.hex_ef.hex_53.Thm_Formalism_MainNotions_PGAL_nV_le
import Theorems.hex_77.hex_36.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
namespace Formalism.MainNotions.PGAL
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D) (C K : ℝ)
    (hR : ThetaRationalityOverField D Z Y) (hK : EmbeddingAgreesOnSubfieldUpToConjugation D) (hA : ConjugateDatumSingularValueBound D L Cj C) (hm : RealPlaceHeightSumNonneg D) (hI : EmbeddingIsometryIdentity D Z Y Cj) :
    ConjugationNormInvariance D Z Y ∧ ThetaAdjointPositiveScalar D L Z Y C ∧ LogEigenvalueDeviation D L Z Y C ∧ LogEigenvaluesConjugateInvariant D Z Y ∧
      (0 ≤ C → 0 ≤ InnerProductFormulaField.Lp D L → InnerProductFormulaField.Lp D L ≤ K * L.La → LogEigenvalueLowerBound D L Z Y (C * K)) := by
  have hc := conjugation_norm_invariance_holds D Z Y
  have hD := stmtD D L Z Y Cj C hR hK hA hI hc
  have hl := stmtDlog D L Z Y C hR hD
  exact ⟨hc, hD, hl, stmtConj D L Z Y C hR hD hc,
    fun h0 h1 h2 => log_singular_value_bound_scaled D L Z Y C K hm hl h0 h1 h2 (nV_le D.R)⟩
end Formalism.MainNotions.PGAL
