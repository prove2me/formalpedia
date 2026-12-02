-- Prove2me | solution 1 for DynEdgeOrient.claim_4_11
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T13:54:24.515854+00:00
-- url     : https://prove2.me/submissions/0122e388-ebab-42fd-825d-01cdadc224ee

import Mathlib
import Definitions.hex_b1.hex_5a.Def_DynEdgeOrient_Hierarchy

namespace Sol_DEO_4_11

open DynEdgeOrient

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- The predicate defining `closure`. -/
def ClosedP (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ T : Finset V) : Prop :=
  S₀ ⊆ T ∧ ∀ v, v ∉ T → ∃ t ∈ Finset.Icc lo hi, (edgesBetween ends (G t) {v} T).card < 2 * α

lemma edgesBetween_mono (ends : E → V × V) (F : Finset E) (v : V) {T T' : Finset V}
    (h : T ⊆ T') : edgesBetween ends F {v} T ⊆ edgesBetween ends F {v} T' := by
  intro e
  simp only [edgesBetween, Finset.mem_filter, Finset.mem_singleton]
  rintro ⟨he, h1 | h2⟩
  · exact ⟨he, Or.inl ⟨h1.1, h h1.2⟩⟩
  · exact ⟨he, Or.inr ⟨h h2.1, h2.2⟩⟩

lemma closedP_inter (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V)
    {T₁ T₂ : Finset V} (h₁ : ClosedP ends G α lo hi S₀ T₁) (h₂ : ClosedP ends G α lo hi S₀ T₂) :
    ClosedP ends G α lo hi S₀ (T₁ ⊓ T₂) := by
  refine ⟨Finset.subset_inter h₁.1 h₂.1, fun v hv => ?_⟩
  rw [Finset.inf_eq_inter, Finset.mem_inter, not_and_or] at hv
  rcases hv with hv | hv
  · obtain ⟨t, ht, hc⟩ := h₁.2 v hv
    exact ⟨t, ht, lt_of_le_of_lt (Finset.card_le_card
      (edgesBetween_mono ends _ v (by rw [Finset.inf_eq_inter]; exact Finset.inter_subset_left))) hc⟩
  · obtain ⟨t, ht, hc⟩ := h₂.2 v hv
    exact ⟨t, ht, lt_of_le_of_lt (Finset.card_le_card
      (edgesBetween_mono ends _ v (by rw [Finset.inf_eq_inter]; exact Finset.inter_subset_right))) hc⟩

lemma closure_closed (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V) :
    ClosedP ends G α lo hi S₀ (DynEdgeOrient.closure ends G α lo hi S₀) := by
  unfold DynEdgeOrient.closure
  have key : ∀ s : Finset (Finset V), (∀ T ∈ s, ClosedP ends G α lo hi S₀ T) →
      ClosedP ends G α lo hi S₀ (s.inf id) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨by simp, fun v hv => ?_⟩
      simp at hv
    | insert a s ha ih =>
      intro h
      rw [Finset.inf_insert]
      exact closedP_inter ends G α lo hi S₀ (h a (Finset.mem_insert_self _ _))
        (ih fun T hT => h T (Finset.mem_insert_of_mem hT))
  apply key
  intro T hT
  exact (Finset.mem_filter.1 hT).2

lemma closure_le (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ T : Finset V)
    (h : ClosedP ends G α lo hi S₀ T) : DynEdgeOrient.closure ends G α lo hi S₀ ⊆ T := by
  unfold DynEdgeOrient.closure
  exact Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

lemma subset_closure (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V) :
    S₀ ⊆ closure ends G α lo hi S₀ := (closure_closed ends G α lo hi S₀).1

/-- Edges not entirely inside a total set do not change during its window. -/
lemma filter_const (ends : E → V × V) (G : ℕ → Finset E) {R : Finset V} {lo hi : ℕ}
    (hT : IsTotal ends G R lo hi) (P : E → Prop) [DecidablePred P]
    (hP : ∀ e, P e → ¬((ends e).1 ∈ R ∧ (ends e).2 ∈ R)) :
    ∀ t, lo ≤ t → t ≤ hi → (G t).filter P = (G lo).filter P := by
  intro t hlo
  induction t, hlo using Nat.le_induction with
  | base => intro _; rfl
  | succ t hlt ih =>
    intro hthi
    rw [← ih (by omega)]
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hp⟩
      refine ⟨?_, hp⟩
      by_contra hne
      exact hP e hp (hT t hlt (by omega) e (Finset.mem_symmDiff.2 (Or.inr ⟨he, hne⟩)))
    · rintro ⟨he, hp⟩
      refine ⟨?_, hp⟩
      by_contra hne
      exact hP e hp (hT t hlt (by omega) e (Finset.mem_symmDiff.2 (Or.inl ⟨he, hne⟩)))

lemma between_const (ends : E → V × V) (G : ℕ → Finset E) {R : Finset V} {lo hi : ℕ}
    (hT : IsTotal ends G R lo hi) {v : V} (hv : v ∉ R) :
    ∀ t, lo ≤ t → t ≤ hi → edgesBetween ends (G t) {v} R = edgesBetween ends (G lo) {v} R := by
  unfold edgesBetween
  apply filter_const ends G hT
  rintro e h ⟨h1, h2⟩
  simp only [Finset.mem_singleton] at h
  rcases h with h | h
  · exact hv (h.1 ▸ h1)
  · exact hv (h.2 ▸ h2)

lemma between_add_le (ends : E → V × V) (F : Finset E) (T : Finset V) {v : V} (hv : v ∉ T) :
    (edgesIn ends F T).card + (edgesBetween ends F {v} T).card ≤
      (edgesIn ends F (insert v T)).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro e
    simp only [edgesIn, edgesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Finset.mem_insert]
    tauto
  · rw [Finset.disjoint_left]
    intro e
    simp only [edgesIn, edgesBetween, Finset.mem_filter, Finset.mem_singleton]
    rintro ⟨_, h1, h2⟩ ⟨_, h | h⟩
    · exact hv (h.1 ▸ h1)
    · exact hv (h.2 ▸ h2)

lemma total_all (ends : E → V × V) (G : ℕ → Finset E) (α : ℕ) :
    ∀ ℓ q, IsTotal ends G (hierS ends G α ℓ q) (winLo ℓ q) (winHi ℓ q) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro q t h1 h2 e he
    simp only [winLo, winHi, pow_zero, mul_one] at h1 h2
    have : t = q := by omega
    subst this
    simp only [hierS, leafSet]
    constructor
    · exact Finset.mem_biUnion.2 ⟨e, he, by simp⟩
    · exact Finset.mem_biUnion.2 ⟨e, he, by simp⟩
  | succ ℓ ih =>
    intro q t h1 h2 e he
    rw [hierS]
    have hsub := subset_closure ends G α (winLo (ℓ + 1) q) (winHi (ℓ + 1) q)
      (hierS ends G α ℓ (2 * q) ∪ hierS ends G α ℓ (2 * q + 1))
    simp only [winLo, winHi, pow_succ] at h1 h2
    by_cases ht : t < (2 * q + 1) * 2 ^ ℓ
    · have := ih (2 * q) t (by simp only [winLo]; nlinarith) (by simp only [winHi]; exact ht) e he
      exact ⟨hsub (Finset.mem_union_left _ this.1), hsub (Finset.mem_union_left _ this.2)⟩
    · have := ih (2 * q + 1) t (by simp only [winLo]; omega)
        (by simp only [winHi]; nlinarith) e he
      exact ⟨hsub (Finset.mem_union_right _ this.1), hsub (Finset.mem_union_right _ this.2)⟩

lemma closure_NI (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V)
    (hT : IsTotal ends G (DynEdgeOrient.closure ends G α lo hi S₀) lo hi) :
    IsNearlyIsolated ends G α (DynEdgeOrient.closure ends G α lo hi S₀) lo hi := by
  intro v hv t h1 h2
  obtain ⟨t0, ht0, hc⟩ := (closure_closed ends G α lo hi S₀).2 v hv
  rw [Finset.mem_Icc] at ht0
  rw [between_const ends G hT hv t h1 h2]
  rw [between_const ends G hT hv t0 ht0.1 ht0.2] at hc
  exact hc

lemma leaf_NI (ends : E → V × V) (hends : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ)
    (G : ℕ → Finset E) (hdyn : IsDynamic G (2 ^ K)) (harb : ArbPreserving ends G (2 ^ K) α)
    (q : ℕ) (hq : q < 2 ^ K) :
    IsNearlyIsolated ends G α (hierS ends G α 0 q) (winLo 0 q) (winHi 0 q) := by
  have hT := total_all ends G α 0 q
  intro v hv t h1 h2
  simp only [winLo, winHi, pow_zero, mul_one] at h1 h2 hT
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (hdyn q hq)
  have hS : hierS ends G α 0 q = {(ends e).1, (ends e).2} := by
    simp only [hierS, leafSet, he, Finset.singleton_biUnion]
  have hmem : e ∈ symmDiff (G q) (G (q + 1)) := by rw [he]; exact Finset.mem_singleton_self e
  -- a time `s ∈ {q, q+1}` where `e` is present
  obtain ⟨s, hs1, hs2, hes⟩ : ∃ s, q ≤ s ∧ s ≤ q + 1 ∧ e ∈ G s := by
    rcases Finset.mem_symmDiff.1 hmem with h | h
    · exact ⟨q, le_refl _, by omega, h.1⟩
    · exact ⟨q + 1, by omega, le_refl _, h.1⟩
  rw [between_const ends G hT hv t h1 h2, ← between_const ends G hT hv s hs1 hs2]
  have hadd := between_add_le ends (G s) (hierS ends G α 0 q) hv
  have harbs := harb s (by omega) (insert v (hierS ends G α 0 q))
  have hcard : (insert v (hierS ends G α 0 q)).card = 3 := by
    rw [Finset.card_insert_of_notMem hv, hS, Finset.card_pair (hends e)]
  have hin : 1 ≤ (edgesIn ends (G s) (hierS ends G α 0 q)).card := by
    apply Finset.card_pos.2
    refine ⟨e, ?_⟩
    simp only [edgesIn, Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_singleton]
    simp [hes]
  rw [hcard] at harbs
  omega

theorem main (ends : E → V × V) (hends : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ)
    (G : ℕ → Finset E) (hdyn : IsDynamic G (2 ^ K)) (harb : ArbPreserving ends G (2 ^ K) α) :
    IsSpecial ends G α K := by
  intro ℓ hℓ q hq
  refine ⟨total_all ends G α ℓ q, ?_⟩
  cases ℓ with
  | zero => exact leaf_NI ends hends α K G hdyn harb q (by simpa using hq)
  | succ m =>
    have hT := total_all ends G α (m + 1) q
    rw [hierS] at hT ⊢
    exact closure_NI ends G α _ _ _ hT

end Sol_DEO_4_11

theorem solution {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) (hends : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ) (G : ℕ → Finset E)
    (hdyn : DynEdgeOrient.IsDynamic G (2 ^ K))
    (harb : DynEdgeOrient.ArbPreserving ends G (2 ^ K) α) :
    DynEdgeOrient.IsSpecial ends G α K :=
  Sol_DEO_4_11.main ends hends α K G hdyn harb
