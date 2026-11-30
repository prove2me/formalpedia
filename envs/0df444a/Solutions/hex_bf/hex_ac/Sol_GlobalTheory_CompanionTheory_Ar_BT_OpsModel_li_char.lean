-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.li_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:25:35.761531+00:00
-- url     : https://prove2.me/submissions/0710302b-6e88-4bdd-b1ca-b4d7ae2a52f3

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution [IsDomain R] :
    LinearIndependent R (fun χ : T →* Rˣ => fun t => ((χ t : Rˣ) : R)) := by
  have := (linearIndependent_monoidHom T R).comp (fun χ : T →* Rˣ => (Units.coeHom R).comp χ)
    (fun a b h => MonoidHom.ext fun t => Units.ext (DFunLike.congr_fun h t))
  exact this
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
