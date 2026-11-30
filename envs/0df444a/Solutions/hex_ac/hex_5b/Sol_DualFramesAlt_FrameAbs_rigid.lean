-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.rigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:16.366896+00:00
-- url     : https://prove2.me/submissions/b606c48e-867d-4560-81bd-9f248089a262

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_e0.hex_68.Thm_DualFramesAlt_FrameAbs_span_pow_le
import Theorems.hex_2c.hex_12.Thm_DualFramesAlt_FrameAbs_invariants_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M) (a : A) (o' : O)
    (ha : σ a - a ∈ (Ideal.span {π ^ M} : Ideal A))
    (hb : a - algebraMap O A o' ∈ (Ideal.span {π} : Ideal A)) :
    a - algebraMap O A o' ∈ (Ideal.span {π ^ M} : Ideal A) := by
  obtain ⟨o, ho⟩ := invariants_const h M hM a ha
  have hoo : o = o' := by
    apply sub_eq_zero.mp
    apply h.hinj
    have := Ideal.sub_mem _ hb (span_pow_le π hM ho)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  rw [← hoo]; exact ho
end DualFramesAlt.FrameAbs
