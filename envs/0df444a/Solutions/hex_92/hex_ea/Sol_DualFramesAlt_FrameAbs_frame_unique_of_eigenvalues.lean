-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.frame_unique_of_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:00.446059+00:00
-- url     : https://prove2.me/submissions/88f0308f-194a-435a-a13d-dadf2e57a211

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_3e.hex_31.Thm_DualFramesAlt_FrameAbs_MatIn_mono
import Theorems.hex_f9.hex_85.Thm_DualFramesAlt_FrameAbs_MatIn_exists_smul
import Theorems.hex_fd.hex_1f.Thm_DualFramesAlt_FrameAbs_span_pow_mono
import Theorems.hex_58.hex_77.Thm_DualFramesAlt_FrameAbs_cancel_pow
import Theorems.hex_ff.hex_9b.Thm_DualFramesAlt_FrameAbs_mat_core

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
variable {σ : A →+* A} {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution {Γ : Matrix (Fin d) (Fin d) A}
    (hσ : ∀ a : A, σ a - a ∈ (Ideal.span {π} : Ideal A))
    (hΓ : MatIn (Ideal.span {π}) (Γ - 1)) (hπ : π ∈ nonZeroDivisors A)
    (hσπ : ∀ y : ℕ, σ (π ^ y) - (ev y + 1) * π ^ y ∈ (Ideal.span {π ^ (y + 1)} : Ideal A))
    (hnzd : ∀ (y : ℕ) (a : A), 1 ≤ y → ev y * a ∈ (Ideal.span {π} : Ideal A) →
      a ∈ (Ideal.span {π} : Ideal A))
    (M : ℕ) (hM : 1 ≤ M) (D : Matrix (Fin d) (Fin d) A) (h1 : MatIn (Ideal.span {π}) D)
    (h2 : MatIn (Ideal.span {π ^ M}) (Γ * D.map σ - D)) : MatIn (Ideal.span {π ^ M}) D := by
  suffices key : ∀ n, 1 ≤ n → n ≤ M → MatIn (Ideal.span {π ^ n}) D from key M hM le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; rw [pow_one]; exact h1
  | succ n hn ih =>
    intro hle
    obtain ⟨U, hU⟩ := (ih (by omega)).exists_smul
    obtain ⟨R, hR⟩ := mat_core hσ hΓ hσπ n U
    have h2' : MatIn (Ideal.span {π ^ (n + 1)}) (π ^ n • (ev n • U + π • R)) := by
      rw [← hR, ← hU]; exact h2.mono (span_pow_mono π hle)
    intro i j
    have e1 := h2' i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at e1
    have e2 := cancel_pow hπ e1
    have e3 : ev n * U i j ∈ (Ideal.span {π} : Ideal A) := by
      have := Ideal.sub_mem _ e2 (Ideal.mul_mem_right (R i j) _ (Ideal.mem_span_singleton_self π))
      rwa [add_sub_cancel_right] at this
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hnzd n (U i j) hn e3)
    rw [hU, Matrix.smul_apply, smul_eq_mul, ← hs]
    exact Ideal.mem_span_singleton'.mpr ⟨s, by ring⟩
end DualFramesAlt.FrameAbs
