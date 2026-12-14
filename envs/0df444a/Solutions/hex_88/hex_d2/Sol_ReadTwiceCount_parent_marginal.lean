-- Prove2me | solution 1 for ReadTwiceCount.parent_marginal
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:54.350008+00:00
-- url     : https://prove2.me/submissions/69b5d702-6829-4364-8ea9-9b2b137009fe

import Mathlib
import Definitions.hex_e6.hex_12.Def_ReadTwiceCount_stateDesc

open ReadTwiceCount

variable {M : ℕ}

private theorem splitClause (H : Formula M) (h : Lit M) (hd : IsDangling H h)
    (ho : H.occ h.1 = 1) :
    ∃ C, H.clauses.Perm (C :: (removeClause H h).clauses) ∧
      C.Perm (h :: otherLits H h) := by
  have hi : danglingIdx H h < H.clauses.length := by
    unfold danglingIdx
    apply List.findIdx_lt_length_of_exists
    simpa using hd.2 ho
  refine ⟨H.clauses[danglingIdx H h], (List.getElem_cons_eraseIdx_perm hi).symm, ?_⟩
  rw [otherLits, List.getD_eq_getElem _ _ hi]
  apply List.perm_cons_erase
  exact of_decide_eq_true (List.findIdx_getElem (xs := H.clauses)
    (p := fun C => decide (h ∈ C)) (w := hi))

private theorem onlyOccurrence {H G : Formula M} {h : Lit M} {C L : List (Lit M)}
    (hc : H.clauses.Perm (C :: G.clauses)) (hl : C.Perm (h :: L))
    (ho : H.occ h.1 = 1) :
    (∀ D ∈ G.clauses, ∀ x ∈ D, x.1 ≠ h.1) ∧ (∀ x ∈ L, x.1 ≠ h.1) := by
  let p := fun x : Lit M => decide (x.1 = h.1)
  change (H.clauses.map (List.countP p)).sum = 1 at ho
  rw [(hc.map _).sum_eq, List.map_cons, List.sum_cons, hl.countP_eq p,
    List.countP_cons, if_pos (show p h = true by simp [p])] at ho
  have hG : (G.clauses.map (List.countP p)).sum = 0 := by omega
  have hL : L.countP p = 0 := by omega
  constructor
  · intro D hD
    have hD0 : D.countP p = 0 :=
      List.sum_eq_zero_iff.mp hG _ (List.mem_map_of_mem hD)
    simpa [p] using List.countP_eq_zero.mp hD0
  · simpa [p] using List.countP_eq_zero.mp hL

private def toggle (h : Lit M) (σ : Fin M → Bool) : Fin M → Bool :=
  Function.update σ h.1 (!σ h.1)

private theorem balanced (h : Lit M) (S : Finset (Fin M → Bool))
    (hS : ∀ σ ∈ S, toggle h σ ∈ S) :
    (S.filter fun σ => σ h.1 = h.2).card = (S.filter fun σ => σ h.1 ≠ h.2).card := by
  have inv (σ : Fin M → Bool) : toggle h (toggle h σ) = σ := by
    simp [toggle]
  refine Finset.card_bij' (fun σ _ => toggle h σ) (fun σ _ => toggle h σ)
    ?_ ?_ (fun σ _ => inv σ) (fun σ _ => inv σ)
  · intro σ hσ
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hS σ hs, by simp [toggle, he]⟩
  · intro σ hσ
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hσ
    refine Finset.mem_filter.mpr ⟨hS σ hs, ?_⟩
    simp only [toggle, Function.update_self]
    revert he
    cases σ h.1 <;> cases h.2 <;> decide

-- S is the set of models after removing the clause, T before removing it.
-- B says every other literal fails; U is the part of S outside B.
private theorem modelCounts (h : Lit M) (S T : Finset (Fin M → Bool))
    (B : (Fin M → Bool) → Prop) [DecidablePred B]
    (hS : ∀ σ ∈ S, toggle h σ ∈ S)
    (hB : ∀ σ, B (toggle h σ) ↔ B σ)
    (hT : ∀ σ, σ ∈ T ↔ σ ∈ S ∧ (σ h.1 = h.2 ∨ ¬ B σ)) :
    2 * (T.filter fun σ => σ h.1 ≠ h.2).card + (S.filter B).card = S.card ∧
    2 * T.card = S.card + 2 * (T.filter fun σ => σ h.1 ≠ h.2).card := by
  let U := S.filter fun σ => ¬ B σ
  have hU : ∀ σ ∈ U, toggle h σ ∈ U := by
    intro σ hσ
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hS σ hs, fun b => hb ((hB σ).mp b)⟩
  let r := fun σ : Fin M → Bool => σ h.1 = h.2
  have ht : T.filter r = S.filter r := by
    ext σ
    simp only [Finset.mem_filter, hT, r]
    tauto
  have hf : (T.filter fun σ => ¬ r σ) = (U.filter fun σ => ¬ r σ) := by
    ext σ
    simp only [Finset.mem_filter, hT, r, U]
    tauto
  have s := Finset.card_filter_add_card_filter_not (s := S) r
  have t := Finset.card_filter_add_card_filter_not (s := T) r
  have u := Finset.card_filter_add_card_filter_not (s := U) r
  have b : (S.filter B).card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not B
  rw [ht, hf] at t
  rw [balanced h S hS] at s t
  rw [balanced h U hU] at u
  change 2 * (T.filter fun σ => ¬ r σ).card + (S.filter B).card = S.card ∧
    2 * T.card = S.card + 2 * (T.filter fun σ => ¬ r σ).card
  rw [hf]
  simp only [r, ne_eq] at s t u ⊢
  omega

private theorem ratios {f z a b : ℕ} (hz : 0 < z) (hp : 0 < (f : ℚ) / z)
    (h₁ : 2 * f + b = a) (h₂ : 2 * z = a + 2 * f) :
    (f : ℚ) / z = (1 - (b : ℚ) / a) / (2 - (b : ℚ) / a) ∧
    1 / ((f : ℚ) / z) - 1 = 1 / (1 - (b : ℚ) / a) := by
  have hz' : 0 < (z : ℚ) := by exact_mod_cast hz
  have hf : 0 < (f : ℚ) := by simpa using (lt_div_iff₀ hz').mp hp
  have ha : 0 < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have e₁ : 2 * (f : ℚ) + b = a := by exact_mod_cast h₁
  have e₂ : 2 * (z : ℚ) = a + 2 * (f : ℚ) := by exact_mod_cast h₂
  have u : 1 - (b : ℚ) / a = 2 * f / (a : ℚ) := by field_simp; linarith
  have v : 2 - (b : ℚ) / a = 2 * z / (a : ℚ) := by field_simp; linarith
  rw [u, v]
  constructor
  · field_simp
  · field_simp
    linarith

theorem solution {M : ℕ} (H : Formula M) (h : Lit M) (hRT : ReadTwice H)
    (hN : Normalized H) (hD : IsDangling H h) (hP : IsPositive H h) (hocc : H.occ h.1 = 1) :
    pFalse H h = (1 - prefixQ H h) / (2 - prefixQ H h) ∧
      yCoord H h = 1 / (1 - prefixQ H h) := by
  obtain ⟨C, hc, hl⟩ := splitClause H h hD hocc
  obtain ⟨hg, hx⟩ := onlyOccurrence hc hl hocc
  let S := Finset.univ.filter fun σ : Fin M → Bool => (removeClause H h).eval σ = true
  let T := Finset.univ.filter fun σ : Fin M → Bool => H.eval σ = true
  let B := fun σ : Fin M → Bool => ∀ x ∈ otherLits H h, σ x.1 ≠ x.2
  have hS : ∀ σ ∈ S, toggle h σ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Formula.eval,
      List.all_eq_true, List.any_eq_true, beq_iff_eq]
    intro σ hs D hd
    obtain ⟨x, hxd, he⟩ := hs D hd
    exact ⟨x, hxd, by rw [toggle, Function.update_of_ne (hg D hd x hxd), he]⟩
  have hB (σ) : B (toggle h σ) ↔ B σ := by
    unfold B
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hxl
    rw [toggle, Function.update_of_ne (hx x hxl)]
  have hT (σ) : σ ∈ T ↔ σ ∈ S ∧ (σ h.1 = h.2 ∨ ¬ B σ) := by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [B, Formula.eval,
      hc.all_eq, List.all_cons, hl.any_eq, List.any_cons, Bool.and_eq_true, Bool.or_eq_true,
      List.any_eq_true, beq_iff_eq, not_forall, exists_prop, ne_eq, not_not]
    exact and_comm
  have counts := modelCounts h S T B hS hB hT
  simp only [S, T, B, Finset.filter_filter] at counts
  exact ratios hP.1 hP.2 counts.1 counts.2
