-- Prove2me | solution 1 for UpperTheory.Gal.LocD.jacA_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:30:57.017407+00:00
-- url     : https://prove2.me/submissions/00eb0f41-52fa-476f-8a30-cecbdf28d243

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_93.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_SgMemUnipB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix MeasureTheory UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocD
variable {E : Type} [Field E] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.Gal.LocD
theorem _root_.solution {σ : E ≃+* E} {π : Representation ℂ (GL (Fin n) E) V} {A : V →ₗ[ℂ] V} (hA : Semi σ π A) (v : V) :
    jacA hA (Submodule.Quotient.mk v) = Submodule.Quotient.mk (A v) := rfl
end UpperTheory.Gal.LocD
