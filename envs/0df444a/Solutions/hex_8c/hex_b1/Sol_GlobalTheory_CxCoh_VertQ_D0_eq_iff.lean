-- Prove2me | solution 1 for GlobalTheory.CxCoh.VertQ.D0_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:10:55.182765+00:00
-- url     : https://prove2.me/submissions/5b09aa38-27b6-48f9-a239-1b3a094251dc

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_07.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniverses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertQ
universe a b
namespace GlobalTheory.CxCoh.VertQ
theorem _root_.solution {C' : Type b} [Category.{0} C'] (L : Cx C') (g : L.M0.c0) (c : L.T1) :
    L.D0 g = c ↔ (∀ T T' (φ : T ⟶ T'), g T' - L.M0.map φ (g T) = c.1 T T' φ) ∧
      ∀ T, L.d0 T (g T) = c.2 T := by
  constructor
  · rintro rfl; exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  · rintro ⟨h1, h2⟩
    refine Prod.ext ?_ ?_
    · funext T T' φ; exact h1 T T' φ
    · funext T; exact h2 T
end GlobalTheory.CxCoh.VertQ
