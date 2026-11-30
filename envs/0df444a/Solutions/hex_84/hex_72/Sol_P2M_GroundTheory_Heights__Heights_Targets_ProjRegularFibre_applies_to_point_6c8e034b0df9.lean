-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ProjRegularFibre_applies_to_point_6c8e034b0df9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:48.592298+00:00
-- url     : https://prove2.me/submissions/13b8fea4-bd85-45a9-8c88-05a8ff17e341

import Mathlib
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_93.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_KerEqBotOfCoord
import Definitions.hex_52.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsPushForwardOpen
import Definitions.hex_41.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegular
import Definitions.hex_27.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularFibre
import Definitions.hex_2b.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularDens
import Definitions.hex_a2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_DivPushResSideInhabitants
import Theorems.hex_63.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Targets_PushForwardOpen_hyps_inhabited_7418cd2b398c
import Theorems.hex_be.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjRegular_hyps_inhabited_e4b102391dac
import Theorems.hex_80.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjRegularFibre_hyps_inhabited_dd720390f625
import Theorems.hex_ac.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjRegularDens_hyps_inhabited_a19f3c65e280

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.Targets
namespace ProjRegularFibre
theorem _root_.solution (h : ProjRegularFibre.Statement) :
    ∀ᵐ y, ((projCoord ProjectiveLineResolution.res ProjRegular.projFirstCoordinate ∘ Subtype.val : ProjRegular.pointV → Fin 0 → ℂ)
      ⁻¹' {y} ∩ projRegular ProjectiveLineResolution.res ProjRegular.projFirstCoordinate (ptAtlas ProjRegular.pointV)).Finite := by
  obtain ⟨h1, h2, h3⟩ := ProjRegularFibre.hyps_inhabited
  exact h Unit (PBlk 2) ⊥ ProjectiveLineResolution.JJ 0 ProjectiveLineResolution.res ProjRegular.projFirstCoordinate ProjRegular.pointV
    (ptAtlas ProjRegular.pointV) h1 h2 h3
end ProjRegularFibre
end GroundTheory.Heights₂.Heights.Targets
