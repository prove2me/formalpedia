-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OnlyStab.ratGL_thetaE
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:27:11.171054+00:00
-- url     : https://prove2.me/submissions/543d39d2-74eb-408e-8bd7-a323fc8ec0a7

import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_UnitaryBC_conjAd_algebraMap

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

open Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB

theorem solution {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {n : ℕ} (d : GL (Fin n) E) :
    ratGL E n (thetaE E n d) = thetaA E n (ratGL E n d) := by
  apply Units.ext
  funext i j
  change
    algebraMap E (Ad E) (conjE E ((d⁻¹).val j i)) =
      conjAd E (((ratGL E n d)⁻¹).val j i)
  rw [← map_inv (ratGL E n) d]
  change
    algebraMap E (Ad E) (conjE E ((d⁻¹).val j i)) =
      conjAd E (algebraMap E (Ad E) ((d⁻¹).val j i))
  simpa only [conjE, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv] using
    (GlobalTheory.UnitaryBC.conjAd_algebraMap
      (E := E) ((d⁻¹).val j i)).symm
