-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.family_degree_ratio_unit_of_degree_and_prodBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:39:30.549996+00:00
-- url     : https://prove2.me/submissions/1f85b55d-f823-4756-9246-84f54fbb4c2a

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_2f.hex_6c.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_degree_ratio_unit_bound_of_formal_degree_ratio
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 C1 : ℝ)
namespace Formalism.MainNotions
namespace AuxiliaryNormPrimes
theorem _root_.solution (C : ℝ) (h90 : OnePlaceEstimates.FamilyBesselFormulas Fm)
    (hStep : ∀ Cn, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i => DegStep (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C1)
    (hProd : ∀ Cn, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i => ProdBound (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C) :
    AuxiliaryNormPrimes.FamilyDegreeRatioUnitStep Fm Cg cb Cu cT CT C0 C1 :=
  ⟨C, fun Cn => Formalism.MainNotions.S.OwnEv.mono (fun _ _ x i H => AuxiliaryNormPrimes.degree_ratio_unit_bound_of_formal_degree_ratio _ _ _ _ _ _ _ _ _ _ Cn C1 C H.1 H.2 (h90 x i))
    ((hStep Cn).and (hProd Cn))⟩
end AuxiliaryNormPrimes
end Formalism.MainNotions
