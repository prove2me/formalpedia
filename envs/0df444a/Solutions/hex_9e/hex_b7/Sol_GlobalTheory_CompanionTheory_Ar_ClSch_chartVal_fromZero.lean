-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_fromZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:51:19.747806+00:00
-- url     : https://prove2.me/submissions/16ee14a1-46ab-4e53-9f5a-82efef22ffda

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {g : rees o x} (hu : IsUnit (ev g)) (a : grading o x 0) :
    chartVal g hu (fromZeroRingHom (grading o x) _ a) = ev (a : rees o x) := by
  have h : (fromZeroRingHom (grading o x) (Submonoid.powers g) a).val =
      algebraMap (rees o x) (Localization.Away g) a := by
    simp only [fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, val_mk]
    exact Localization.mk_one_eq_algebraMap _
  change locVal g hu (fromZeroRingHom (grading o x) _ a).val = _
  rw [h]
  exact IsLocalization.Away.lift_eq g hu _
end GlobalTheory.CompanionTheory.Ar.ClSch
