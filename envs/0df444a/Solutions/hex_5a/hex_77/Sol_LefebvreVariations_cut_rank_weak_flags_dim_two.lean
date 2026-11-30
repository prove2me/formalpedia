-- Prove2me | solution 1 for LefebvreVariations.cut_rank_weak_flags_dim_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:18:00.8237+00:00
-- url     : https://prove2.me/submissions/9f34ffb7-3347-4de6-917e-7561a878f3c8

import Mathlib


lemma wf_lower_mem_iff {L : ℕ} (S : Finset (Fin L))
    (hS : ∀ i j : Fin L, j ≤ i → i ∈ S → j ∈ S) (i : Fin L) : i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have h := Finset.card_le_card (show Finset.Iic i ⊆ S from
      fun j hj => hS i j (Finset.mem_Iic.1 hj) hi)
    rw [Fin.card_Iic] at h
    omega
  · intro h
    by_contra hi
    have h' := Finset.card_le_card (show S ⊆ Finset.Iio i from
      fun j hj => Finset.mem_Iio.2 (lt_of_not_ge fun hij => hi (hS j i hij hj)))
    rw [Fin.card_Iio] at h'
    omega

lemma wf_finrank_mid {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hq : Module.finrank (ZMod 2) V = 2)
    (W : Submodule (ZMod 2) V) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) : Module.finrank (ZMod 2) W = 1 := by
  have hle := Submodule.finrank_le W
  have hne0 : Module.finrank (ZMod 2) W ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.1 h)
  have hne2 : Module.finrank (ZMod 2) W ≠ 2 := fun h =>
    h1 (Submodule.eq_top_of_finrank_eq (h.trans hq.symm))
  omega

lemma wf_sum (L : ℕ) : ∑ p ∈ Finset.range (L + 1), (p + 1) = (L + 2).choose 2 := by
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    show _ = (n + 2 + 1).choose (1 + 1)
    rw [Nat.choose_succ_succ (n + 2) 1, Nat.choose_one_right]
    simp only [Nat.reduceSucc]
    omega

noncomputable def wfGen {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {L : ℕ}
    (U : Fin L → Submodule (ZMod 2) V) (v0 : V) : V := by
  classical
  exact if h : ∃ i, U i ≠ ⊥ ∧ U i ≠ ⊤ then
    (Submodule.exists_mem_ne_zero_of_ne_bot h.choose_spec.1).choose else v0

lemma wfGen_ne {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {L : ℕ}
    (U : Fin L → Submodule (ZMod 2) V) {v0 : V} (hv0 : v0 ≠ 0) : wfGen U v0 ≠ 0 := by
  unfold wfGen
  split_ifs with h
  · exact (Submodule.exists_mem_ne_zero_of_ne_bot h.choose_spec.1).choose_spec.2
  · exact hv0

lemma wf_mid {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hq : Module.finrank (ZMod 2) V = 2) {L : ℕ}
    (U : Fin L → Submodule (ZMod 2) V) (hU : Antitone U) (v0 : V) (i : Fin L)
    (h0 : U i ≠ ⊥) (h1 : U i ≠ ⊤) : U i = Submodule.span (ZMod 2) {wfGen U v0} := by
  have key : ∀ j, U j ≠ ⊥ → U j ≠ ⊤ → ∀ w ∈ U j, w ≠ 0 → U i = Submodule.span (ZMod 2) {w} := by
    intro j hj0 hj1 w hw hw0
    have hi1 := wf_finrank_mid hq (U i) h0 h1
    have hj1' := wf_finrank_mid hq (U j) hj0 hj1
    have hij : U i = U j := by
      rcases le_total i j with hij | hij
      · exact (Submodule.eq_of_le_of_finrank_eq (hU hij) (hj1'.trans hi1.symm)).symm
      · exact Submodule.eq_of_le_of_finrank_eq (hU hij) (hi1.trans hj1'.symm)
    rw [hij]
    exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hw)
      ((finrank_span_singleton hw0).trans hj1'.symm)).symm
  have h : ∃ i, U i ≠ ⊥ ∧ U i ≠ ⊤ := ⟨i, h0, h1⟩
  unfold wfGen
  rw [dif_pos h]
  exact key _ h.choose_spec.1 h.choose_spec.2 _
    (Submodule.exists_mem_ne_zero_of_ne_bot h.choose_spec.1).choose_spec.1
    (Submodule.exists_mem_ne_zero_of_ne_bot h.choose_spec.1).choose_spec.2

theorem solution (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (L : ℕ) (hq : Module.finrank (ZMod 2) V = 2) :
    Nat.card {U : Fin L → Submodule (ZMod 2) V // Antitone U} ≤
        (∏ j ∈ Finset.Icc 1 2, (2 ^ j - 1)) * (L + 2).choose 2 ∧
      (∏ j ∈ Finset.Icc 1 2, (2 ^ j - 1)) * (L + 2).choose 2 ≤ 2 ^ (2 * (2 + 1) / 2) * (L + 1) ^ 2 := by
  classical
  have hprod : (∏ j ∈ Finset.Icc 1 2, (2 ^ j - 1)) = 3 := by decide
  rw [hprod]
  refine ⟨?_, ?_⟩
  swap
  · have hc : (L + 2).choose 2 ≤ (L + 1) ^ 2 := by
      rw [Nat.choose_two_right, show L + 2 - 1 = L + 1 by omega]
      apply Nat.div_le_of_le_mul
      nlinarith
    norm_num
    omega
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let _ : Fintype V := Fintype.ofFinite V
  have hV : Nat.card V = 4 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), hq, ZMod.card]; rfl
  have hnz : Nat.card {v : V // v ≠ 0} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, hV]
    simp
  have hT : Nat.card ((Σ p : Fin (L + 1), Fin (p.val + 1)) × {v : V // v ≠ 0}) =
      3 * (L + 2).choose 2 := by
    rw [Nat.card_prod, Nat.card_sigma, hnz, ← wf_sum, mul_comm]
    simp [Fin.sum_univ_eq_sum_range (fun p => p + 1)]
  rw [← hT]
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hq
  obtain ⟨v0, hv0⟩ : ∃ v : V, v ≠ 0 := exists_ne 0
  let P : (Fin L → Submodule (ZMod 2) V) → Finset (Fin L) := fun U =>
    Finset.univ.filter (fun i => U i ≠ ⊥)
  let R : (Fin L → Submodule (ZMod 2) V) → Finset (Fin L) := fun U =>
    Finset.univ.filter (fun i => U i = ⊤)
  have hRP : ∀ U, R U ⊆ P U := fun U i hi => by
    simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hi]; exact top_ne_bot
  have hPL : ∀ U, (P U).card ≤ L := fun U => by
    simpa using Finset.card_le_univ (P U)
  let f : {U : Fin L → Submodule (ZMod 2) V // Antitone U} →
      (Σ p : Fin (L + 1), Fin (p.val + 1)) × {v : V // v ≠ 0} := fun U =>
    (⟨⟨(P U.1).card, Nat.lt_succ_of_le (hPL U.1)⟩,
      ⟨(R U.1).card, Nat.lt_succ_of_le (Finset.card_le_card (hRP U.1))⟩⟩,
     ⟨wfGen U.1 v0, wfGen_ne U.1 hv0⟩)
  apply Nat.card_le_card_of_injective f
  rintro ⟨U, hU⟩ ⟨U', hU'⟩ heq
  have hp : (P U).card = (P U').card := congrArg (fun x => x.1.1.val) heq
  have hr : (R U).card = (R U').card := congrArg (fun x => x.1.2.val) heq
  have hg : wfGen U v0 = wfGen U' v0 := congrArg (fun x => x.2.val) heq
  have lowP : ∀ W : Fin L → Submodule (ZMod 2) V, Antitone W →
      ∀ i j : Fin L, j ≤ i → i ∈ P W → j ∈ P W := by
    intro W hW i j hji hi
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi (le_bot_iff.1 (h ▸ hW hji))
  have lowR : ∀ W : Fin L → Submodule (ZMod 2) V, Antitone W →
      ∀ i j : Fin L, j ≤ i → i ∈ R W → j ∈ R W := by
    intro W hW i j hji hi
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact top_le_iff.1 (hi ▸ hW hji)
  have hbot : ∀ i, U i ≠ ⊥ ↔ U' i ≠ ⊥ := fun i => by
    have h1 := wf_lower_mem_iff _ (lowP U hU) i
    have h2 := wf_lower_mem_iff _ (lowP U' hU') i
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2, hp]
  have htop : ∀ i, U i = ⊤ ↔ U' i = ⊤ := fun i => by
    have h1 := wf_lower_mem_iff _ (lowR U hU) i
    have h2 := wf_lower_mem_iff _ (lowR U' hU') i
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2, hr]
  apply Subtype.ext
  funext i
  show U i = U' i
  by_cases h0 : U i = ⊥
  · have h0' : U' i = ⊥ := by
      by_contra h
      exact (hbot i).2 h h0
    rw [h0, h0']
  by_cases h1 : U i = ⊤
  · rw [h1, ((htop i).1 h1)]
  have h0' : U' i ≠ ⊥ := (hbot i).1 h0
  have h1' : U' i ≠ ⊤ := fun h => h1 ((htop i).2 h)
  rw [wf_mid hq U hU v0 i h0 h1, wf_mid hq U' hU' v0 i h0' h1', hg]
