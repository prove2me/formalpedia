-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_glueBundles_second_of_first_ed1c1c5e26ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:01.60285+00:00
-- url     : https://prove2.me/submissions/01bff070-c9ac-4b0b-92d1-556daeeadd64

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
import Theorems.hex_86.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_compat_iff_e263a2f20509
import Theorems.hex_81.hex_36.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_frame_iff_33f56ce12463

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace GlueBundles
theorem _root_.solution (hA : GroundTheory.Heights₂.Heights.Model.GlueBundles.Statement) :
    GlueBundles.Statement := by
  intro X hX S D
  have := hX.1
  have := hX.2
  refine (GlueBundles.frame_iff X S).1 (fun E₀ Ep h0 hp γ => ?_) D.E₀ D.E D.isVB₀ D.isVB D.γ
  obtain ⟨E, hE, α, β, hc⟩ := hA X (toSpecZ X) S E₀ Ep h0 hp γ
  exact ⟨E, hE, α, β, fun p => (GlueBundles.compat_iff _ _ _ _ _ _ _ _ E α (β p) (γ p)).1 (hc p)⟩
end GlueBundles
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
