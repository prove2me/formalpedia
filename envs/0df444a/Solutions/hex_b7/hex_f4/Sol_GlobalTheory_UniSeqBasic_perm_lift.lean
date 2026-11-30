-- Prove2me | solution 1 for GlobalTheory.UniSeqBasic.perm_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:42:35.000385+00:00
-- url     : https://prove2.me/submissions/a7a7bb16-f598-45bb-8d0f-c3b775d39f84

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.UniSeqBasic
namespace GlobalTheory.UniSeqBasic
theorem _root_.solution {α β : Type} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ γ : List α, γ.map f = l → ∃ γ' : List α, γ.Perm γ' ∧ γ'.map f = l' := by
  induction h with
  | nil => intro γ hγ; exact ⟨γ, List.Perm.refl _, hγ⟩
  | cons x _ ih =>
    intro γ hγ
    rcases γ with _ | ⟨a, γ⟩
    · simp at hγ
    · simp only [List.map_cons, List.cons.injEq] at hγ
      obtain ⟨γ', h1, h2⟩ := ih γ hγ.2
      exact ⟨a :: γ', h1.cons a, by simp [h2, hγ.1]⟩
  | swap x y l =>
    intro γ hγ
    rcases γ with _ | ⟨a, _ | ⟨b, γ⟩⟩
    · simp at hγ
    · simp at hγ
    · simp only [List.map_cons, List.cons.injEq] at hγ
      exact ⟨b :: a :: γ, List.Perm.swap _ _ _, by simp [hγ.1, hγ.2.1, hγ.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro γ hγ
    obtain ⟨γ1, p1, e1⟩ := ih1 γ hγ
    obtain ⟨γ2, p2, e2⟩ := ih2 γ1 e1
    exact ⟨γ2, p1.trans p2, e2⟩
end GlobalTheory.UniSeqBasic
