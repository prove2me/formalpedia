-- Prove2me | solution 1 for GlobalTheory.NormalApprox.norm_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:04:00.819837+00:00
-- url     : https://prove2.me/submissions/2a04b071-a0cc-42a0-8edf-3470d6728a56

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T]
namespace GlobalTheory.NormalApprox
theorem _root_.solution [IsDomain T] : Monotone (norm (T := T)) := by
  intro S S' h x ⟨hx, s, hs, hs0, hsx⟩
  have hle : gen S ≤ gen S' := Algebra.adjoin_mono (by exact_mod_cast h)
  letI : Algebra (gen S) (gen S') := (Subalgebra.inclusion hle).toAlgebra
  haveI : IsScalarTower (gen S) (gen S') T := .of_algebraMap_eq fun _ => rfl
  exact ⟨hx.tower_top, s, hle hs, hs0, hle hsx⟩
end GlobalTheory.NormalApprox
