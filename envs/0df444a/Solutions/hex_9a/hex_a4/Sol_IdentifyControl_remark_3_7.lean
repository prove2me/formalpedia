-- Prove2me | solution 1 for IdentifyControl.remark_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:40.552363+00:00
-- url     : https://prove2.me/submissions/47c9f17e-7ede-49f2-93ce-7947af1aef82

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

/-! # Remark 3.7: identifying sets in the binary setting -/

namespace IdentifyControl

/-- **Remark 3.7** (arXiv:2602.16311v1, p. 7): for `X = {χ_F : F ∈ 𝓕}` ⊆ `{0,1}^E`, a set `S` is
identifying iff `(F Δ F') ∩ S ≠ ∅` for all distinct `F, F' ∈ 𝓕`. -/
theorem remark_3_7_main {E : Type} [DecidableEq E] (𝓕 : Set (Finset E)) (S : Finset E) :
    IsIdentifying {x | ∃ F ∈ 𝓕, x = Digraph.indicator F} S ↔
      ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → (symmDiff F F' ∩ S).Nonempty := by
  have hind : ∀ (F F' : Finset E) (e : E),
      Digraph.indicator F e ≠ Digraph.indicator F' e ↔ e ∈ symmDiff F F' := by
    intro F F' e
    rw [Finset.mem_symmDiff]
    unfold Digraph.indicator
    by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ F' <;> simp [h1, h2]
  constructor
  · intro h F hF F' hF' hne
    have hx : Digraph.indicator F ≠ Digraph.indicator F' := by
      intro heq
      apply hne
      ext e
      have := congrFun heq e
      by_contra hc
      exact (hind F F' e).2 (by
        rw [Finset.mem_symmDiff]; tauto) this
    obtain ⟨e, heS, hd⟩ := h _ ⟨F, hF, rfl⟩ _ ⟨F', hF', rfl⟩ hx
    exact ⟨e, Finset.mem_inter.2 ⟨(hind F F' e).1 hd, heS⟩⟩
  · rintro h _ ⟨F, hF, rfl⟩ _ ⟨F', hF', rfl⟩ hx
    have hne : F ≠ F' := by rintro rfl; exact hx rfl
    obtain ⟨e, he⟩ := h F hF F' hF' hne
    rw [Finset.mem_inter] at he
    exact ⟨e, he.2, (hind F F' e).2 he.1⟩

end IdentifyControl

open IdentifyControl

theorem solution {E : Type} [DecidableEq E] (𝓕 : Set (Finset E)) (S : Finset E) :
    IsIdentifying {x | ∃ F ∈ 𝓕, x = Digraph.indicator F} S ↔
      ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → (symmDiff F F' ∩ S).Nonempty :=
  IdentifyControl.remark_3_7_main 𝓕 S
