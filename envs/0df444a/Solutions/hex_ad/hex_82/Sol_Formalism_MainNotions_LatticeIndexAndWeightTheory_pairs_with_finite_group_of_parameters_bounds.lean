-- Prove2me | solution 1 for Formalism.MainNotions.LatticeIndexAndWeightTheory.pairs_with_finite_group_of_parameters_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:00:05.958819+00:00
-- url     : https://prove2.me/submissions/f1578637-0db5-4634-8fc0-aa5b2b0db170

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_fa.hex_ab.Def_Formalism_ThetaLiftIndependence_Statement
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeIndexAndWeightTheory
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeIndexAndWeightTheory
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
    (h0 : adm11 D large₂ C' Cl Cg cb Cu cT CT C0) (h : Conclusion1 D large₂ X C' Cl Cg cb Cu cT CT C0) :
    PairsWithFiniteGroup D large₂ C' Cl Cg cb Cu cT CT C0 := by
  unfold Conclusion1 at h
  unfold adm11 UnitaryVolumeMass.stIrr UnitaryVolumeMass.cIrr at h0
  intro hK u u' hne t hG
  by_cases hr : D.s.relevant t
  · exact ((h hK).2.1 u u' t hne hr hG).1
  · exact h0 hK.1 u u' t hr
end Formalism.MainNotions.LatticeIndexAndWeightTheory
