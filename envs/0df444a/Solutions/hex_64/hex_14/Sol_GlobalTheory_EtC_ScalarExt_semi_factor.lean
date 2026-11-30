-- Prove2me | solution 1 for GlobalTheory.EtC.ScalarExt.semi_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:18:27.672045+00:00
-- url     : https://prove2.me/submissions/10f2733a-8bca-4556-aaac-7f8d8c416cae

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ScalarExt
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {φ}
namespace GlobalTheory.EtC.ScalarExt
theorem _root_.solution {I : Cx R} {J : Cx S} (σ : SemiMap I J)
    (hl : ∀ (U : Scheme.{0}) (s : ℤ) (r : ULift.{1} R) (a : Sec (I.X s) U), σ.app U s (r • a) = liftHom φ r • σ.app U s a)
    (U : Scheme.{0}) (s : ℤ) (a : Sec (I.X s) U) :
    σ.app U s a = Sec.map ((semiBar σ hl).f s) ((unitSemi I).app U s a) := by
  have h := (adj φ).homEquiv_unit (I.X s) (J.X s) (((adj φ).homEquiv _ _).symm (semiHom σ hl s))
  rw [Equiv.apply_symm_apply] at h
  refine Eq.trans ?_ ((congrArg (fun f => (f.hom.app (op U)).hom a) h).trans ?_)
  · rfl
  · rfl
end GlobalTheory.EtC.ScalarExt
