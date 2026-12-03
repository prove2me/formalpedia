-- Prove2me | solution 1 for GroundTheory.Global.exists_frobeniusPoint_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:00:39.733652+00:00
-- url     : https://prove2.me/submissions/bc4bf55c-3e7a-4f0f-8abf-462f65607f60

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Theorems.hex_a9.hex_1e.Thm_GroundTheory_Global_nonsingular_pow_iff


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
omit [E.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution {L : Type*} [Field L] [Algebra F L] [CharP L p] [PerfectRing L p]
    (P : ((frobeniusTwist E p).baseChange L).toAffine.Point) :
    ∃ R : (E.baseChange L).toAffine.Point, frobeniusPoint E p L R = P := by
  have hroot : ∀ z : L, ∃ w : L, w ^ p = z := fun z =>
    ⟨(frobeniusEquiv L p).symm z, by rw [← frobenius_def, frobenius_apply_frobeniusEquiv_symm]⟩
  rcases P with (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨u', rfl⟩ := hroot u
    obtain ⟨v', rfl⟩ := hroot v
    exact ⟨.some u' v' ((nonsingular_pow_iff E p).mp h), rfl⟩
end GroundTheory.Global
