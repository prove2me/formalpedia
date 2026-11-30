-- Prove2me | solution 1 for Formalism.MainNotions.LocalQuadraticParts.kernel_rationality_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:13.727847+00:00
-- url     : https://prove2.me/submissions/a32af528-4eb1-494b-93cd-227dfd3ad901

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalQuadraticParts
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField IsDedekindDomain
namespace Formalism.MainNotions.LocalQuadraticParts
theorem _root_.solution (D : D7) : KernelRationality D ↔ LowKernelRationality D ∧ HighKernelRationality D ∧ ∀ u, (D.fm u).PRat := by
  unfold KernelRationality LowKernelRationality HighKernelRationality
  constructor
  · rintro ⟨hK, hP⟩
    exact ⟨fun u i hi => hK u i (by omega), fun u i hi _ => hK u i hi, hP⟩
  · rintro ⟨hL, hT, hP⟩
    refine ⟨fun u i hi => ?_, hP⟩
    by_cases h3 : i + 3 ≤ D.R.m
    · exact hL u i h3
    · exact hT u i hi (by omega)
end Formalism.MainNotions.LocalQuadraticParts
