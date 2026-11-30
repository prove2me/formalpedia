-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_phi_apply_ef7654e29443
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:15:02.411347+00:00
-- url     : https://prove2.me/submissions/2c7f4096-750c-40ef-a4ea-da8da80c3d8e

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
attribute [local instance] graphIdxFintype
variable {k : Type} [Field k] {N m : ℕ}
variable (W : Ideal (NumbersDVR.MRing (graphIdx N m) k))
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
theorem _root_.solution (f : Kleiman.Poly k N) :
    phi W f = algebraMap (NumbersDVR.MRing (graphIdx N m) k ⧸ W)
      (FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W)) (Ideal.Quotient.mk W (baseRen k N m f)) := rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
