-- Prove2me | solution 1 for GroundTheory.Global.Isogeny.comap_bijective_of_degree_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:00:50.131425+00:00
-- url     : https://prove2.me/submissions/385bbe78-c65d-47ed-89ff-e224d79d9985

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]
omit [E.IsElliptic] [CharP F p] [PerfectRing F p] hp
namespace GroundTheory.Global
namespace Isogeny
theorem _root_.solution {E₁ E₂ : WeierstrassCurve F} [E₁.IsElliptic]
    [E₂.IsElliptic] (ψ : Isogeny E₁ E₂) (h : ψ.degree = 1) : Function.Bijective ψ.comap := by
  refine ⟨ψ.comap.toRingHom.injective, fun z => ?_⟩
  have htop : (⊤ : IntermediateField F E₁.toAffine.FunctionField) ≤ ψ.comap.fieldRange := by
    rw [← relfinrank_eq_one_iff, relfinrank_top_right]
    exact h
  exact AlgHom.mem_fieldRange.mp (htop trivial)
end Isogeny
end GroundTheory.Global
