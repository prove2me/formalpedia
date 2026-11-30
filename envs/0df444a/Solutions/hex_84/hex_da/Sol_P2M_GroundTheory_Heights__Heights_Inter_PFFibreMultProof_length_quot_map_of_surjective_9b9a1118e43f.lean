-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_length_quot_map_of_surjective_9b9a1118e43f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T04:14:10.812853+00:00
-- url     : https://prove2.me/submissions/4312cdbb-a6dd-4382-aa5b-8e439a4be7c3

import Mathlib
import Definitions.hex_79.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreSum
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_66.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreMult
import Theorems.hex_d6.hex_59.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_VerticalPartMultiplicity_length_self_eq_of_ringEquiv_635abfc27369


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.PFFibreMultProof
namespace GroundTheory.Heights₂.Heights.Inter.PFFibreMultProof
theorem _root_.solution {L L' : Type*} [CommRing L] [CommRing L'] (θ : L →+* L')
    (hθ : Function.Surjective θ) (I : Ideal L) (hker : RingHom.ker θ ≤ I) :
    Module.length L' (L' ⧸ I.map θ) = Module.length L (L ⧸ I) := by
  have hk : RingHom.ker ((Ideal.Quotient.mk (I.map θ)).comp θ) = I := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective _ hθ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr hker
  let τ : L ⧸ I ≃+* L' ⧸ I.map θ := (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hθ))
  have e1 : Module.length L (L ⧸ I) = Module.length (L ⧸ I) (L ⧸ I) :=
    Module.length_eq_of_surjective (by exact Ideal.Quotient.mk_surjective)
  have e2 : Module.length L' (L' ⧸ I.map θ) = Module.length (L' ⧸ I.map θ) (L' ⧸ I.map θ) :=
    Module.length_eq_of_surjective (by exact Ideal.Quotient.mk_surjective)
  rw [e1, e2, ObjectsChow.VerticalPartMultiplicity.length_self_eq_of_ringEquiv τ]
end GroundTheory.Heights₂.Heights.Inter.PFFibreMultProof
