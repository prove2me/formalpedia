-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_localMult_map_c6b563552cbf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:50.943188+00:00
-- url     : https://prove2.me/submissions/238f865f-d427-4493-9708-dc0910b0fa97

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
import Theorems.hex_58.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_surjective_a48c3a6c41a5
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_comap_map_red_bd3b79ee48f3
import Theorems.hex_ed.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedModule_eq_of_surjective_2c49ffad9549
import Theorems.hex_24.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_VerticalPartMultiplicity_length_localizedModule_quotient_981ab8107018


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
theorem _root_.solution (hF : Function.Surjective (Int.castRingHom F)) {J W' : Ideal (MRing (PBlk n))}
    [hW' : W'.IsPrime] (hJ : RingHom.ker (red n F) ≤ J) (hJW : J ≤ W') :
    localMult (J.map (red n F)) (W'.map (red n F)) = ReciprocityTheory.ChartRestriction.G.Geo.multAt J W' := by
  have hsurj := red_surjective (n := n) hF
  have hkW : RingHom.ker (red n F) ≤ W' := hJ.trans hJW
  have hQ : (W'.map (red n F)).IsPrime := Ideal.map_isPrime_of_surjective hsurj hkW
  let e : (MRing (PBlk n) ⧸ J) ≃+* (MvPolynomial (Fin n) F ⧸ J.map (red n F)) :=
    (Ideal.quotEquivOfEq (by rw [← RingHom.comap_ker, Ideal.mk_ker, comap_map_red hF hJ])).trans
      (RingHom.quotientKerEquivOfSurjective
        (f := (Ideal.Quotient.mk (J.map (red n F))).comp (red n F))
        (Ideal.Quotient.mk_surjective.comp hsurj))
  have he : ∀ x, e (Ideal.Quotient.mk J x) = Ideal.Quotient.mk _ (red n F x) := fun _ => rfl
  have hlen := NumbersDVR.length_localizedModule_eq_of_surjective (red n F) hsurj (W'.map (red n F)) W'
    (comap_map_red hF hkW).symm _ _ e.toAddEquiv fun s x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change e (Ideal.Quotient.mk _ (s * y)) = Ideal.Quotient.mk _ (red n F s) * e (Ideal.Quotient.mk _ y)
      rw [he, he, map_mul, map_mul]
  unfold localMult ReciprocityTheory.ChartRestriction.G.Geo.multAt
  rw [dif_pos hQ, dif_pos hW', ← VerticalPartMultiplicity.length_localizedModule_quotient, hlen]
end GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
