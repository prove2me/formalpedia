-- Prove2me | solution 1 for DynEdgeOrient.claim_4_14
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T14:08:19.024095+00:00
-- url     : https://prove2.me/submissions/d083c6f5-1221-4346-8bac-fcdf185cd61d

import Mathlib
import Definitions.hex_e9.hex_f8.Def_DynEdgeOrient_NodeQuantities

namespace Sol_DEO_4_14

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

lemma closure_growth (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V)
    (t : ℕ) (ht : t ∈ Finset.Icc lo hi) :
    (edgesIn ends (G t) S₀).card + 2 * α * (DynEdgeOrient.closure ends G α lo hi S₀ \ S₀).card ≤
      (edgesIn ends (G t) (DynEdgeOrient.closure ends G α lo hi S₀)).card := by
  have hCc := closure_closed ends G α lo hi S₀
  have hCle := closure_le ends G α lo hi S₀
  generalize DynEdgeOrient.closure ends G α lo hi S₀ = C at hCc hCle
  have key : ∀ n, ∀ T : Finset V, S₀ ⊆ T → T ⊆ C → C.card - T.card = n →
      (edgesIn ends (G t) S₀).card + 2 * α * (T \ S₀).card ≤ (edgesIn ends (G t) T).card →
      (edgesIn ends (G t) S₀).card + 2 * α * (C \ S₀).card ≤ (edgesIn ends (G t) C).card := by
    intro n
    induction n with
    | zero =>
      intro T _ hTC hn hT
      have : T = C := Finset.eq_of_subset_of_card_le hTC (by omega)
      rw [← this]; exact hT
    | succ n ih =>
      intro T h0 hTC hn hT
      have hne : ¬ ClosedP ends G α lo hi S₀ T := by
        intro hcl
        have := Finset.card_le_card (hCle T hcl)
        omega
      unfold ClosedP at hne
      push Not at hne
      obtain ⟨v, hvT, hv⟩ := hne h0
      have hvC : v ∈ C := by
        by_contra hvC
        obtain ⟨t0, ht0, hc⟩ := hCc.2 v hvC
        have := Finset.card_le_card (edgesBetween_mono ends (G t0) v hTC)
        have := hv t0 ht0
        omega
      have hv0 : v ∉ S₀ := fun h => hvT (h0 h)
      refine ih (insert v T) (h0.trans (Finset.subset_insert _ _)) (Finset.insert_subset hvC hTC)
        ?_ ?_
      · rw [Finset.card_insert_of_notMem hvT]; omega
      · have h1 := between_add_le ends (G t) T hvT
        have h2 := hv t ht
        rw [Finset.insert_sdiff_of_notMem _ hv0,
          Finset.card_insert_of_notMem (fun h => hvT (Finset.mem_sdiff.1 h).1)]
        nlinarith
  exact key _ S₀ subset_rfl hCc.1 rfl (by simp)

lemma union_decomp (ends : E → V × V) (F : Finset E) (S1 S2 : Finset V) :
    (edgesIn ends F (S1 ∪ S2)).card + (edgesIn ends F (S1 ∩ S2)).card =
      (edgesIn ends F S1).card + (edgesIn ends F S2).card +
        (edgesBetween ends F (S1 \ (S1 ∩ S2)) (S2 \ (S1 ∩ S2))).card := by
  have hU : edgesIn ends F (S1 ∪ S2) = (edgesIn ends F S1 ∪ edgesIn ends F S2) ∪
      edgesBetween ends F (S1 \ (S1 ∩ S2)) (S2 \ (S1 ∩ S2)) := by
    ext e
    simp only [edgesIn, edgesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_inter]
    tauto
  have hI : edgesIn ends F (S1 ∩ S2) = edgesIn ends F S1 ∩ edgesIn ends F S2 := by
    ext e
    simp only [edgesIn, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hD : Disjoint (edgesIn ends F S1 ∪ edgesIn ends F S2)
      (edgesBetween ends F (S1 \ (S1 ∩ S2)) (S2 \ (S1 ∩ S2))) := by
    rw [Finset.disjoint_left]
    intro e
    simp only [edgesIn, edgesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_inter]
    tauto
  rw [hU, hI, Finset.card_union_of_disjoint hD]
  have := Finset.card_union_add_card_inter (edgesIn ends F S1) (edgesIn ends F S2)
  omega

lemma split_const (ends : E → V × V) (G : ℕ → Finset E) {R : Finset V} {lo hi : ℕ}
    (hT : IsTotal ends G R lo hi) (hlh : lo ≤ hi) (W : Finset V) :
    (edgesIn ends (G lo) W).card + (edgesIn ends (G hi) (R ∩ W)).card =
      (edgesIn ends (G hi) W).card + (edgesIn ends (G lo) (R ∩ W)).card := by
  let P : E → Prop := fun e => ((ends e).1 ∈ W ∧ (ends e).2 ∈ W) ∧ ¬((ends e).1 ∈ R ∧ (ends e).2 ∈ R)
  have h : ∀ t, (edgesIn ends (G t) W).card =
      ((G t).filter P).card + (edgesIn ends (G t) (R ∩ W)).card := by
    intro t
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [edgesIn, P, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro e
      simp only [edgesIn, P, Finset.mem_filter, Finset.mem_inter]
      tauto
  have hc := filter_const ends G hT P (fun e h => h.2) hi hlh le_rfl
  rw [h lo, h hi, hc]
  omega

lemma sum_range_double (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

lemma node_ineq (ends : E → V × V) (G : ℕ → Finset E) (α K : ℕ)
    (harb : ArbPreserving ends G (2 ^ K) α) (m q : ℕ) (hmid : (2 * q + 1) * 2 ^ m ≤ 2 ^ K) :
    psi ends G α m (2 * q) + psi ends G α m (2 * q + 1) - psi ends G α (m + 1) q ≥
      2 * ((α : ℤ) * (Xset ends G α (m + 1) q).card + crossAB ends G α (m + 1) q) := by
  have hT1 := total_all ends G α m (2 * q)
  have hT2 := total_all ends G α m (2 * q + 1)
  have hS : hierS ends G α (m + 1) q = DynEdgeOrient.closure ends G α (winLo (m + 1) q)
      (winHi (m + 1) q) (hierS ends G α m (2 * q) ∪ hierS ends G α m (2 * q + 1)) := by
    rw [hierS]
  simp only [psi, Xset, crossAB, Aset, Bset, Yset, child₁, child₂, Nat.add_sub_cancel]
  rw [hS]
  simp only [winLo, winHi] at hT1 hT2 ⊢
  have e1 : 2 * q * 2 ^ m = q * 2 ^ (m + 1) := by ring
  have e2 : (2 * q + 1 + 1) * 2 ^ m = (q + 1) * 2 ^ (m + 1) := by ring
  rw [e1] at hT1 ⊢
  rw [e2] at hT2 ⊢
  generalize hL : q * 2 ^ (m + 1) = L at *
  generalize hH : (q + 1) * 2 ^ (m + 1) = H at *
  generalize hM : (2 * q + 1) * 2 ^ m = M at *
  have hLM : L ≤ M := by rw [← hL, ← hM, pow_succ]; nlinarith
  have hMH : M ≤ H := by rw [← hH, ← hM, pow_succ]; nlinarith
  generalize hierS ends G α m (2 * q) = S1 at *
  generalize hierS ends G α m (2 * q + 1) = S2 at *
  have hsub := subset_closure ends G α L H (S1 ∪ S2)
  generalize hSdef : DynEdgeOrient.closure ends G α L H (S1 ∪ S2) = S at hsub
  have G1 := closure_growth ends G α L H (S1 ∪ S2) L (Finset.mem_Icc.2 ⟨le_rfl, hLM.trans hMH⟩)
  have G2 := closure_growth ends G α L H (S1 ∪ S2) H (Finset.mem_Icc.2 ⟨hLM.trans hMH, le_rfl⟩)
  rw [hSdef] at G1 G2
  have UL := union_decomp ends (G L) S1 S2
  have UH := union_decomp ends (G H) S1 S2
  have C1 := Finset.card_sdiff_add_card_eq_card hsub
  have C2 := Finset.card_union_add_card_inter S1 S2
  have D2 := split_const ends G hT1 hLM S2
  have D1 := split_const ends G hT2 hMH S1
  rw [Finset.inter_comm S2 S1] at D1
  have hF : edgesBetween ends (G H) (S1 \ (S1 ∩ S2)) (S2 \ (S1 ∩ S2)) =
      edgesBetween ends (G L) (S1 \ (S1 ∩ S2)) (S2 \ (S1 ∩ S2)) := by
    unfold edgesBetween
    rw [filter_const ends G hT2 _ ?_ H hMH le_rfl, filter_const ends G hT1 _ ?_ M hLM le_rfl]
    · rintro e h ⟨h1, h2⟩
      simp only [Finset.mem_sdiff, Finset.mem_inter] at h
      tauto
    · rintro e h ⟨h1, h2⟩
      simp only [Finset.mem_sdiff, Finset.mem_inter] at h
      tauto
  rw [hF] at UH
  have hA := harb M (hM ▸ hmid) (S1 ∩ S2)
  have hA' : (edgesIn ends (G M) (S1 ∩ S2)).card ≤ α * (S1 ∩ S2).card :=
    hA.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hC : α * S.card + α * (S1 ∩ S2).card =
      α * (S \ (S1 ∪ S2)).card + α * S1.card + α * S2.card := by
    have := congrArg (fun x => α * x) C2
    simp only [mul_add] at this
    rw [← C1]; simp only [mul_add]; omega
  zify at G1 G2 UL UH D1 D2 hA' hC
  linarith

theorem main (ends : E → V × V) (α K : ℕ) (G : ℕ → Finset E)
    (harb : ArbPreserving ends G (2 ^ K) α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓK : ℓ ≤ K) :
    Psi ends G α K (ℓ - 1) - Psi ends G α K ℓ ≥
      2 * ∑ q ∈ Finset.range (2 ^ (K - ℓ)),
        ((α : ℤ) * (Xset ends G α ℓ q).card + crossAB ends G α ℓ q) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Psi]
  have hpow : 2 ^ (K - m) = 2 * 2 ^ (K - (m + 1)) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow, sum_range_double, Finset.mul_sum, ← Finset.sum_sub_distrib, ge_iff_le]
  apply Finset.sum_le_sum
  intro q hq
  have hq' : q + 1 ≤ 2 ^ (K - (m + 1)) := Finset.mem_range.1 hq
  have h1 := Nat.mul_le_mul_right (2 ^ (m + 1)) hq'
  rw [← pow_add, Nat.sub_add_cancel hℓK] at h1
  have hmid : (2 * q + 1) * 2 ^ m ≤ 2 ^ K := by
    rw [pow_succ] at h1
    calc (2 * q + 1) * 2 ^ m ≤ (q + 1) * (2 ^ m * 2) := by ring_nf; omega
      _ ≤ 2 ^ K := h1
  exact node_ineq ends G α K harb m q hmid


lemma leaf_card (G : ℕ → Finset E) (ends : E → V × V) (K q : ℕ) (hdyn : IsDynamic G (2 ^ K))
    (hq : q < 2 ^ K) (α : ℕ) : (hierS ends G α 0 q).card ≤ 2 := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (hdyn q hq)
  simp only [hierS, leafSet, he, Finset.singleton_biUnion]
  exact Finset.card_le_two

lemma Psi_zero_le (ends : E → V × V) (α K : ℕ) (G : ℕ → Finset E) (hdyn : IsDynamic G (2 ^ K)) :
    Psi ends G α K 0 ≤ 4 * α * 2 ^ K := by
  unfold Psi
  have : ∀ q ∈ Finset.range (2 ^ (K - 0)), psi ends G α 0 q ≤ 4 * α := by
    intro q hq
    have hc := leaf_card G ends K q hdyn (by simpa using hq) α
    unfold psi
    have : (2 * (α : ℤ)) * (hierS ends G α 0 q).card ≤ 2 * α * 2 := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast hc); positivity
    have h0 : (0 : ℤ) ≤ (edgesIn ends (G (winLo 0 q)) (hierS ends G α 0 q)).card := by positivity
    have h1 : (0 : ℤ) ≤ (edgesIn ends (G (winHi 0 q)) (hierS ends G α 0 q)).card := by positivity
    linarith
  calc ∑ q ∈ Finset.range (2 ^ (K - 0)), psi ends G α 0 q
      ≤ ∑ q ∈ Finset.range (2 ^ (K - 0)), (4 * (α : ℤ)) := Finset.sum_le_sum this
    _ = 4 * α * 2 ^ K := by simp; ring

lemma Psi_K_nonneg (ends : E → V × V) (α K : ℕ) (G : ℕ → Finset E)
    (harb : ArbPreserving ends G (2 ^ K) α) : 0 ≤ Psi ends G α K K := by
  simp only [Psi, Nat.sub_self, pow_zero, Finset.sum_range_one, psi, winLo, winHi, zero_mul,
    zero_add, one_mul]
  have h0 := harb 0 (Nat.zero_le _) (hierS ends G α K 0)
  have h1 := harb (2 ^ K) le_rfl (hierS ends G α K 0)
  have h2 : α * ((hierS ends G α K 0).card - 1) ≤ α * (hierS ends G α K 0).card :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  zify at h0 h1 h2
  linarith

lemma telescope (ends : E → V × V) (α K : ℕ) (G : ℕ → Finset E)
    (harb : ArbPreserving ends G (2 ^ K) α) :
    ∀ n ≤ K, 2 * ∑ ℓ ∈ Finset.Icc 1 n, ∑ q ∈ Finset.range (2 ^ (K - ℓ)),
        ((α : ℤ) * (Xset ends G α ℓ q).card + crossAB ends G α ℓ q) ≤
      Psi ends G α K 0 - Psi ends G α K n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    have h1 := ih (by omega)
    have h2 := main ends α K G harb (n + 1) (by omega) hn
    simp only [Nat.add_sub_cancel] at h2
    linarith

theorem bound (ends : E → V × V) (α K : ℕ) (G : ℕ → Finset E) (hdyn : IsDynamic G (2 ^ K))
    (harb : ArbPreserving ends G (2 ^ K) α) :
    2 * (∑ ℓ ∈ Finset.Icc 1 K, ∑ q ∈ Finset.range (2 ^ (K - ℓ)),
        (α * (Xset ends G α ℓ q).card + crossAB ends G α ℓ q) : ℕ) ≤ 4 * α * 2 ^ K := by
  have h := telescope ends α K G harb K le_rfl
  have h0 := Psi_zero_le ends α K G hdyn
  have hK := Psi_K_nonneg ends α K G harb
  have : (2 * (∑ ℓ ∈ Finset.Icc 1 K, ∑ q ∈ Finset.range (2 ^ (K - ℓ)),
        (α * (Xset ends G α ℓ q).card + crossAB ends G α ℓ q) : ℕ) : ℤ) ≤ 4 * α * 2 ^ K := by
    push_cast; linarith
  exact_mod_cast this

end Sol_DEO_4_14

open DynEdgeOrient in
theorem solution :
    ∃ C : ℝ, ∀ (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (_ : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ) (G : ℕ → Finset E),
      IsDynamic G (2 ^ K) → ArbPreserving ends G (2 ^ K) α →
      ((∑ ℓ ∈ Finset.Icc 1 K, ∑ q ∈ Finset.range (2 ^ (K - ℓ)),
          (α * (Xset ends G α ℓ q).card + crossAB ends G α ℓ q) : ℕ) : ℝ) ≤
        C * α * 2 ^ K := by
  refine ⟨2, ?_⟩
  intro V E _ _ _ ends _ α K G hdyn harb
  have h := Sol_DEO_4_14.bound ends α K G hdyn harb
  have h' : ((2 * (∑ ℓ ∈ Finset.Icc 1 K, ∑ q ∈ Finset.range (2 ^ (K - ℓ)),
        (α * (Xset ends G α ℓ q).card + crossAB ends G α ℓ q) : ℕ) : ℕ) : ℝ) ≤
      ((4 * α * 2 ^ K : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith
