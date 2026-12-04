-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ringKrullDim_bot_of_isEmpty_a350a27755f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:32.136553+00:00
-- url     : https://prove2.me/submissions/50ddfb4a-b9e1-4b35-8d4d-37d4e853e819

import Mathlib
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_24.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_JacMinorC
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Definitions.hex_3f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PResExists
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isEmpty_sigma
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
theorem _root_.solution [IsEmpty K] :
    ringKrullDim (MRing ι ℂ ⧸ (⊥ : Ideal (MRing ι ℂ))) = 0 := by
  rw [ringKrullDim_eq_of_ringEquiv
    ((RingEquiv.quotientBot (MRing ι ℂ)).trans (isEmptyRingEquiv ℂ (Σ k, ι k)))]
  exact ringKrullDim_eq_zero_of_field ℂ
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
