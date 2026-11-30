-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_surjective_a48c3a6c41a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:04:47.288249+00:00
-- url     : https://prove2.me/submissions/728f958f-1afc-4c41-98ab-42d9d73510f7

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
theorem _root_.solution (hF : Function.Surjective (Int.castRingHom F)) :
    Function.Surjective (red n F) :=
  (MvPolynomial.map_surjective _ hF).comp (RingEquiv.surjective _)
end GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
