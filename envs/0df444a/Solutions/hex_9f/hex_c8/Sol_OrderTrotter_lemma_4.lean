-- Prove2me | solution 1 for OrderTrotter.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:17:31.172663+00:00
-- url     : https://prove2.me/submissions/857e3871-9a47-4ee9-87ce-3eb2d521aba9

import Mathlib
import Definitions.hex_55.hex_3c.Def_OrderTrotter_ErrorBlock
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain

set_option autoImplicit false

open OrderTrotter

namespace L2Aux

open scoped List

/-- Two-qubit embeddings on disjoint windows commute. -/
lemma embedMat_comm (n a b : ℕ) (A B : QMat 2) (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb : b ≤ n) :
    embedMat n 2 a A * embedMat n 2 b B = embedMat n 2 b B * embedMat n 2 a A := by
  classical
  ext x y
  simp only [Matrix.mul_apply, embedMat, Matrix.of_apply]
  -- the unique intermediate configurations
  set z₁ : Qubits n := fun i => if a ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < a + 2 then y i else x i with hz₁
  set z₂ : Qubits n := fun i => if b ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < b + 2 then y i else x i with hz₂
  by_cases hxy : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) →
      ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = y i
  · rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
    · -- evaluate both terms
      have c1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → x i = z₁ i := by
        intro i hi
        simp only [hz₁]
        rw [if_neg (by omega)]
      have c2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → z₁ i = y i := by
        intro i hi
        simp only [hz₁]
        split_ifs with h
        · rfl
        · exact hxy i (by omega) hi
      have c3 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = z₂ i := by
        intro i hi
        simp only [hz₂]
        rw [if_neg (by omega)]
      have c4 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → z₂ i = y i := by
        intro i hi
        simp only [hz₂]
        split_ifs with h
        · rfl
        · exact hxy i hi (by omega)
      rw [if_pos c1, if_pos c2, if_pos c3, if_pos c4]
      have e1 : (fun t : Fin 2 => bit z₁ (a - 1 + t)) = fun t : Fin 2 => bit y (a - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₁]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_pos (by simp; omega)]
      have e2 : (fun t : Fin 2 => bit z₁ (b - 1 + t)) = fun t : Fin 2 => bit x (b - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₁]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_neg (by simp; omega)]
      have e3 : (fun t : Fin 2 => bit z₂ (b - 1 + t)) = fun t : Fin 2 => bit y (b - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₂]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_pos (by simp; omega)]
      have e4 : (fun t : Fin 2 => bit z₂ (a - 1 + t)) = fun t : Fin 2 => bit x (a - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₂]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_neg (by simp; omega)]
      rw [e1, e2, e3, e4]
      ring
    · intro z _ hz
      by_cases h1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = z i
      · by_cases h2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → z i = y i
        · exfalso
          apply hz
          funext i
          simp only [hz₂]
          split_ifs with h
          · exact h2 i (by omega)
          · exact (h1 i (by omega)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      by_cases h1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → x i = z i
      · by_cases h2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → z i = y i
        · exfalso
          apply hz
          funext i
          simp only [hz₁]
          split_ifs with h
          · exact h2 i (by omega)
          · exact (h1 i (by omega)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hxy
    obtain ⟨i, hia, hib, hne⟩ := hxy
    have hz : ∀ (z : Qubits n) (c d : ℕ),
        ((i : ℕ) + 1 < c ∨ c + 2 ≤ (i : ℕ) + 1) → ((i : ℕ) + 1 < d ∨ d + 2 ≤ (i : ℕ) + 1) →
        ¬ ((∀ k : Fin (n + 1), ((k : ℕ) + 1 < c ∨ c + 2 ≤ (k : ℕ) + 1) → x k = z k) ∧
          (∀ k : Fin (n + 1), ((k : ℕ) + 1 < d ∨ d + 2 ≤ (k : ℕ) + 1) → z k = y k)) := by
      intro z c d hc hd ⟨h1, h2⟩
      exact hne ((h1 i hc).trans (h2 i hd))
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro z _
      by_cases h1 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < b ∨ b + 2 ≤ (k : ℕ) + 1) → x k = z k
      · by_cases h2 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < a ∨ a + 2 ≤ (k : ℕ) + 1) → z k = y k
        · exact absurd ⟨h1, h2⟩ (hz z b a hib hia)
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro z _
      by_cases h1 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < a ∨ a + 2 ≤ (k : ℕ) + 1) → x k = z k
      · by_cases h2 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < b ∨ b + 2 ≤ (k : ℕ) + 1) → z k = y k
        · exact absurd ⟨h1, h2⟩ (hz z a b hia hib)
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-- Local terms on non-adjacent labels commute. -/
lemma term_comm (n : ℕ) (h : ℕ → TwoQubit) (a b : ℕ) (hab : a + 2 ≤ b) :
    Commute (term n h a) (term n h b) := by
  unfold term
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · by_cases hb : 1 ≤ b ∧ b ≤ n
    · rw [if_pos ha, if_pos hb]
      unfold embed
      have := embedMat_comm n a b (h a) (h b) ha.1 hab hb.2
      show Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 a (h a)) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 b (h b)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 b (h b)) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 a (h a))
      rw [← map_mul, ← map_mul, this]
    · rw [if_neg hb]
      exact Commute.zero_right _
  · rw [if_neg ha]
    exact Commute.zero_left _

/-- Evolutions of non-adjacent local terms commute. -/
lemma evol_comm (n : ℕ) (h : ℕ → TwoQubit) (a b : ℕ) (hab : a + 2 ≤ b ∨ b + 2 ≤ a) (s t : ℝ) :
    Commute (evol (term n h a) s) (evol (term n h b) t) := by
  unfold evol
  apply Commute.exp
  apply Commute.smul_left
  apply Commute.smul_right
  rcases hab with hab | hab
  · exact term_comm n h a b hab
  · exact (term_comm n h b a hab).symm

/-! ### Products over lists with the same adjacent-label order -/

/-- `s` and `s'` order every pair of adjacent labels `k, k + 1` in the same way. -/
def SamePrec (s s' : List ℕ) : Prop :=
  ∀ k : ℕ, ([k, k + 1] <+ s ↔ [k, k + 1] <+ s') ∧ ([k + 1, k] <+ s ↔ [k + 1, k] <+ s')

lemma sublist_erase_middle {m l₁ l₂ : List ℕ} {a : ℕ} (ha : a ∉ m) :
    m <+ l₁ ++ a :: l₂ ↔ m <+ l₁ ++ l₂ := by
  constructor
  · intro hm
    obtain ⟨m₁, m₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hm
    rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, rfl, hr⟩
    · exact List.Sublist.append h1 h2
    · exact absurd (List.mem_append_right _ (List.mem_cons_self)) ha
  · intro hm
    exact hm.trans (List.Sublist.append (List.Sublist.refl l₁) (List.sublist_cons_self a l₂))

lemma sublist_cons_of_ne {x y a : ℕ} {t : List ℕ} (hx : x ≠ a) :
    [x, y] <+ a :: t ↔ [x, y] <+ t := by
  rw [List.sublist_cons_iff]
  constructor
  · rintro (h | ⟨r, hr, _⟩)
    · exact h
    · exact absurd (List.cons.inj hr).1 hx
  · exact Or.inl

lemma mem_of_pair_sublist {x y : ℕ} {l : List ℕ} (h : [x, y] <+ l) : x ∈ l ∧ y ∈ l :=
  ⟨h.subset (by simp), h.subset (by simp)⟩

theorem prod_eq_of_samePrec {A : Type*} [Monoid A] (Y : ℕ → A)
    (hY : ∀ a b, a + 2 ≤ b ∨ b + 2 ≤ a → Commute (Y a) (Y b)) :
    ∀ (s' s : List ℕ), s.Nodup → s'.Nodup → s.Perm s' → SamePrec s s' →
      (s.map Y).prod = (s'.map Y).prod
  | [], s, _, _, hp, _ => by rw [hp.eq_nil]
  | a :: t, s, hs, hs', hp, hsame => by
      have ha : a ∈ s := hp.symm.subset List.mem_cons_self
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
      have hat : a ∉ t := (List.nodup_cons.mp hs').1
      have hnd : (l₁ ++ l₂).Nodup :=
        hs.sublist (List.Sublist.append (List.Sublist.refl l₁) (List.sublist_cons_self a l₂))
      have hal : a ∉ l₁ ++ l₂ := by
        have := List.nodup_middle.mp hs
        exact (List.nodup_cons.mp this).1
      -- the labels before `a` in `s` are not adjacent to `a`
      have hcomm : ∀ b ∈ l₁, Commute (Y a) (Y b) := by
        intro b hb
        have hba : [b, a] <+ l₁ ++ a :: l₂ :=
          List.Sublist.append (List.singleton_sublist.mpr hb) (List.cons_sublist_cons.mpr (List.nil_sublist _))
        have hbne : b ≠ a := fun h => hal (h ▸ List.mem_append_left _ hb)
        apply hY
        by_contra hcon
        push Not at hcon
        rcases (show b = a + 1 ∨ b + 1 = a by omega) with h | h
        · subst h
          have := ((hsame a).2.mp hba)
          rw [sublist_cons_of_ne (by omega)] at this
          exact hat (mem_of_pair_sublist this).2
        · subst h
          have := ((hsame b).1.mp hba)
          rw [sublist_cons_of_ne (by omega)] at this
          exact hat (mem_of_pair_sublist this).2
      have key : ((l₁ ++ a :: l₂).map Y).prod = Y a * ((l₁ ++ l₂).map Y).prod := by
        simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        exact ((Commute.list_prod_right _ _ (fun y hy => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          exact hcomm b hb))).eq.symm
      rw [key, List.map_cons, List.prod_cons]
      congr 1
      apply prod_eq_of_samePrec Y hY t (l₁ ++ l₂) hnd (List.nodup_cons.mp hs').2
      · exact (List.perm_middle.symm.trans hp).cons_inv
      · intro k
        constructor
        · by_cases hk : k = a ∨ k + 1 = a
          · constructor
            · intro h
              rcases hk with rfl | rfl
              · exact absurd (mem_of_pair_sublist h).1 hal
              · exact absurd (mem_of_pair_sublist h).2 hal
            · intro h
              rcases hk with rfl | rfl
              · exact absurd (mem_of_pair_sublist h).1 hat
              · exact absurd (mem_of_pair_sublist h).2 hat
          · push Not at hk
            rw [← sublist_erase_middle (a := a) (by simp; omega), (hsame k).1,
              sublist_cons_of_ne hk.1]
        · by_cases hk : k = a ∨ k + 1 = a
          · constructor
            · intro h
              rcases hk with rfl | rfl
              · exact absurd (mem_of_pair_sublist h).2 hal
              · exact absurd (mem_of_pair_sublist h).1 hal
            · intro h
              rcases hk with rfl | rfl
              · exact absurd (mem_of_pair_sublist h).2 hat
              · exact absurd (mem_of_pair_sublist h).1 hat
          · push Not at hk
            rw [← sublist_erase_middle (a := a) (by simp; omega), (hsame k).2,
              sublist_cons_of_ne hk.2]

/-! ### Reversal -/

lemma samePrec_reverse {s s' : List ℕ} (h : SamePrec s s') : SamePrec s.reverse s'.reverse := by
  intro k
  have e1 : ∀ l : List ℕ, [k, k + 1] <+ l.reverse ↔ [k + 1, k] <+ l := fun l => by
    rw [show [k, k + 1] = [k + 1, k].reverse from rfl, List.reverse_sublist]
  have e2 : ∀ l : List ℕ, [k + 1, k] <+ l.reverse ↔ [k, k + 1] <+ l := fun l => by
    rw [show [k + 1, k] = [k, k + 1].reverse from rfl, List.reverse_sublist]
  rw [e1, e1, e2, e2]
  exact ⟨(h k).2, (h k).1⟩

/-! ### The Suzuki gate lists -/

lemma scaleList_append (c : ℝ) (l₁ l₂ : GateList) :
    scaleList c (l₁ ++ l₂) = scaleList c l₁ ++ scaleList c l₂ := by
  simp [scaleList]

lemma scaleList_scaleList (c d : ℝ) (l : GateList) :
    scaleList c (scaleList d l) = scaleList (c * d) l := by
  simp only [scaleList, List.map_map]
  apply List.map_congr_left
  intro g _
  simp [mul_assoc]

lemma scaleList_one (l : GateList) : scaleList 1 l = l := by
  simp [scaleList]

theorem suzukiAux_congr {A : Type*} [Monoid A] (G : ℕ × ℝ → A)
    (hG : ∀ a b : ℕ, a + 2 ≤ b ∨ b + 2 ≤ a → ∀ x y : ℝ, Commute (G (a, x)) (G (b, y)))
    (s s' : List ℕ) (hnd : s.Nodup) (hnd' : s'.Nodup) (hp : s.Perm s') (hsame : SamePrec s s') :
    ∀ (k : ℕ) (c : ℝ), ((scaleList c (suzukiListAux s k)).map G).prod =
      ((scaleList c (suzukiListAux s' k)).map G).prod := by
  intro k
  induction k with
  | zero =>
    intro c
    have hsweep : ∀ l l' : List ℕ, l.Nodup → l'.Nodup → l.Perm l' → SamePrec l l' →
        ((l.map (fun j => (j, c * (1 / 2 : ℝ)))).map G).prod =
          ((l'.map (fun j => (j, c * (1 / 2 : ℝ)))).map G).prod := by
      intro l l' h1 h2 h3 h4
      rw [List.map_map, List.map_map]
      exact prod_eq_of_samePrec (fun j => G (j, c * (1 / 2 : ℝ)))
        (fun a b hab => hG a b hab _ _) l' l h1 h2 h3 h4
    simp only [suzukiListAux, suzuki2List, scaleList_append]
    simp only [scaleList, List.map_map, List.map_append, List.prod_append]
    have e : ∀ l : List ℕ, List.map (G ∘ (fun g : ℕ × ℝ => (g.1, c * g.2)) ∘ fun j => (j, (1 / 2 : ℝ))) l =
        (l.map (fun j => (j, c * (1 / 2 : ℝ)))).map G := by
      intro l
      rw [List.map_map]
      rfl
    rw [e, e, e, e]
    rw [hsweep s s' hnd hnd' hp hsame,
      hsweep s.reverse s'.reverse (List.nodup_reverse.mpr hnd) (List.nodup_reverse.mpr hnd')
        ((List.reverse_perm s).trans (hp.trans (List.reverse_perm s').symm)) (samePrec_reverse hsame)]
  | succ k ih =>
    intro c
    simp only [suzukiListAux, scaleList_append, scaleList_scaleList, List.map_append,
      List.prod_append]
    simp only [ih]

/-! ### The label sequence of a permutation -/

lemma pair_sublist_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ) (a b : ℕ),
    [a, b] <+ List.ofFn f ↔ ∃ i j : Fin n, i < j ∧ f i = a ∧ f j = b
  | 0, f, a, b => by simp
  | n + 1, f, a, b => by
    rw [List.ofFn_succ, List.sublist_cons_iff, pair_sublist_ofFn]
    constructor
    · rintro (⟨i, j, hij, hi, hj⟩ | ⟨r, hr, hsub⟩)
      · exact ⟨i.succ, j.succ, Fin.succ_lt_succ_iff.mpr hij, hi, hj⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        rw [List.singleton_sublist, List.mem_ofFn] at hsub
        obtain ⟨j, hj⟩ := hsub
        exact ⟨0, j.succ, Fin.succ_pos j, rfl, hj⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      cases i using Fin.cases with
      | zero =>
        right
        refine ⟨[b], by rw [hi], ?_⟩
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' => exact List.singleton_sublist.mpr (List.mem_ofFn.mpr ⟨j', hj⟩)
      | succ i' =>
        left
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j' => exact ⟨i', j', Fin.succ_lt_succ_iff.mp hij, hi, hj⟩

lemma seq_pair {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : ℕ) :
    [a, b] <+ seq π ↔ ∃ i j : Fin n, i < j ∧ (π i : ℕ) + 1 = a ∧ (π j : ℕ) + 1 = b := by
  unfold seq
  exact pair_sublist_ofFn _ a b

lemma seq_prec_up {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    [k, k + 1] <+ seq π ↔ pattern π k = true := by
  rw [seq_pair]
  unfold pattern pos
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    have hk1 : 1 ≤ k := by omega
    have hkn : k + 1 ≤ n := by have := (π j).isLt; omega
    simp only [decide_eq_true_eq]
    refine ⟨hk1, hkn, ?_⟩
    rw [dif_pos (show 1 ≤ k ∧ k ≤ n by omega), dif_pos (show 1 ≤ k + 1 ∧ k + 1 ≤ n by omega)]
    have e1 : π.symm ⟨k - 1, by omega⟩ = i := by
      rw [Equiv.symm_apply_eq]; ext; simp; omega
    have e2 : π.symm ⟨k + 1 - 1, by omega⟩ = j := by
      rw [Equiv.symm_apply_eq]; ext; simp; omega
    rw [e1, e2]
    exact Nat.add_lt_add_right hij 1
  · intro hpat
    simp only [decide_eq_true_eq] at hpat
    obtain ⟨hk1, hkn, hlt⟩ := hpat
    rw [dif_pos (show 1 ≤ k ∧ k ≤ n by omega), dif_pos (show 1 ≤ k + 1 ∧ k + 1 ≤ n by omega)] at hlt
    refine ⟨π.symm ⟨k - 1, by omega⟩, π.symm ⟨k + 1 - 1, by omega⟩, ?_, ?_, ?_⟩
    · exact Fin.lt_def.mpr (by omega)
    · simp; omega
    · simp

lemma seq_prec_down {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    [k + 1, k] <+ seq π ↔ (1 ≤ k ∧ k + 1 ≤ n ∧ pattern π k = false) := by
  rw [seq_pair]
  unfold pattern pos
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    have hk1 : 1 ≤ k := by omega
    have hkn : k + 1 ≤ n := by have := (π i).isLt; omega
    refine ⟨hk1, hkn, ?_⟩
    simp only [decide_eq_false_iff_not, not_and, not_lt]
    intro _ _
    rw [dif_pos (show 1 ≤ k ∧ k ≤ n by omega), dif_pos (show 1 ≤ k + 1 ∧ k + 1 ≤ n by omega)]
    have e1 : π.symm ⟨k - 1, by omega⟩ = j := by
      rw [Equiv.symm_apply_eq]; ext; simp; omega
    have e2 : π.symm ⟨k + 1 - 1, by omega⟩ = i := by
      rw [Equiv.symm_apply_eq]; ext; simp; omega
    rw [e1, e2]
    have := Fin.lt_def.mp hij
    omega
  · rintro ⟨hk1, hkn, hpat⟩
    simp only [decide_eq_false_iff_not, not_and, not_lt] at hpat
    have hle := hpat hk1 hkn
    rw [dif_pos (show 1 ≤ k ∧ k ≤ n by omega), dif_pos (show 1 ≤ k + 1 ∧ k + 1 ≤ n by omega)] at hle
    have hne : π.symm ⟨k + 1 - 1, by omega⟩ ≠ π.symm ⟨k - 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val (π.symm.injective h)
      simp at this
      omega
    refine ⟨π.symm ⟨k + 1 - 1, by omega⟩, π.symm ⟨k - 1, by omega⟩, ?_, ?_, ?_⟩
    · have := Fin.val_injective.ne hne
      exact Fin.lt_def.mpr (by omega)
    · simp
    · simp; omega

lemma samePrec_seq {n : ℕ} {π π' : Equiv.Perm (Fin n)} (hc : pattern π = pattern π') :
    SamePrec (seq π) (seq π') := fun k =>
  ⟨by rw [seq_prec_up, seq_prec_up, hc], by rw [seq_prec_down, seq_prec_down, hc]⟩

lemma seq_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (seq π).Nodup := by
  unfold seq
  rw [List.nodup_ofFn]
  intro i j hij
  simp only [add_left_inj] at hij
  exact π.injective (Fin.ext hij)

lemma seq_perm {n : ℕ} (π π' : Equiv.Perm (Fin n)) : (seq π).Perm (seq π') := by
  have h1 : seq π = List.ofFn ((fun i : Fin n => (i : ℕ) + 1) ∘ π) := rfl
  have h2 : seq π' = List.ofFn ((fun i : Fin n => (i : ℕ) + 1) ∘ π') := rfl
  rw [h1, h2]
  exact (Equiv.Perm.ofFn_comp_perm π _).trans (Equiv.Perm.ofFn_comp_perm π' _).symm

/-! ### Gate deletion -/

lemma keep_suzukiListAux (P : ℕ → Prop) [DecidablePred P] (s : List ℕ) :
    ∀ k : ℕ, keep P (suzukiListAux s k) = suzukiListAux (s.filter P) k := by
  have hscale : ∀ (c : ℝ) (L : GateList), keep P (scaleList c L) = scaleList c (keep P L) := by
    intro c L
    simp only [keep, scaleList, List.filter_map]
    rfl
  intro k
  induction k with
  | zero =>
    simp only [suzukiListAux, suzuki2List, keep, List.filter_append, List.filter_map,
      List.filter_reverse]
    rfl
  | succ k ih =>
    have happ : ∀ L₁ L₂ : GateList, keep P (L₁ ++ L₂) = keep P L₁ ++ keep P L₂ := by
      intro L₁ L₂
      simp [keep, List.filter_append]
    simp only [suzukiListAux, happ, hscale, ih]

lemma pair_sublist_filter (P : ℕ → Prop) [DecidablePred P] (s : List ℕ) (a b : ℕ) :
    [a, b] <+ s.filter P ↔ [a, b] <+ s ∧ P a ∧ P b := by
  constructor
  · intro h
    refine ⟨h.trans List.filter_sublist, ?_, ?_⟩
    · have := (mem_of_pair_sublist h).1
      simpa using (List.mem_filter.mp this).2
    · have := (mem_of_pair_sublist h).2
      simpa using (List.mem_filter.mp this).2
  · rintro ⟨h, ha, hb⟩
    have := h.filter (fun x => decide (P x))
    simpa [List.filter, ha, hb] using this

end L2Aux

open L2Aux in
/-- Lemma 4 (arXiv:2610.03672v1, p. 7). -/
theorem solution (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (p : ℕ) (hp : Even p)
    (hp2 : 2 ≤ p) (π₁ π₂ : Equiv.Perm (Fin n)) (j : ℕ) (hj : 1 ≤ j) (hjp : j + p ≤ n)
    (hc : ∀ i : Fin p, pattern π₁ (j + i) = pattern π₂ (j + i)) :
    errBlock n h p π₁ j = errBlock n h p π₂ j := by
  have hmin : min (j + p) n = j + p := min_eq_left hjp
  -- equal patterns on the window
  have hpat : ∀ k, j ≤ k → k + 1 ≤ j + p → pattern π₁ k = pattern π₂ k := by
    intro k hk1 hk2
    have := hc ⟨k - j, by omega⟩
    simp only at this
    rwa [show j + (k - j) = k by omega] at this
  -- the windowed Suzuki formulas agree
  have hwin : ∀ a : ℕ, j ≤ a → suzukiWin n h p π₁ (Finset.Icc a (j + p)) =
      suzukiWin n h p π₂ (Finset.Icc a (j + p)) := by
    intro a ha
    funext τ
    unfold suzukiWin prodFormula suzukiList
    rw [keep_suzukiListAux, keep_suzukiListAux]
    rw [← scaleList_one (suzukiListAux ((seq π₁).filter _) _),
      ← scaleList_one (suzukiListAux ((seq π₂).filter _) _)]
    refine suzukiAux_congr (gate (term n h) τ) (fun a b hab x y => evol_comm n h a b hab _ _)
      _ _ ((seq_nodup π₁).filter _) ((seq_nodup π₂).filter _) ((seq_perm π₁ π₂).filter _) ?_ _ 1
    intro k
    rw [pair_sublist_filter, pair_sublist_filter, pair_sublist_filter, pair_sublist_filter]
    constructor
    · constructor
      · rintro ⟨h1, h2, h3⟩
        simp only [Finset.mem_Icc] at h2 h3
        refine ⟨?_, by simpa using h2, by simpa using h3⟩
        rw [seq_prec_up] at h1 ⊢
        rw [← hpat k (by omega) (by omega)]
        exact h1
      · rintro ⟨h1, h2, h3⟩
        simp only [Finset.mem_Icc] at h2 h3
        refine ⟨?_, by simpa using h2, by simpa using h3⟩
        rw [seq_prec_up] at h1 ⊢
        rw [hpat k (by omega) (by omega)]
        exact h1
    · constructor
      · rintro ⟨h1, h2, h3⟩
        simp only [Finset.mem_Icc] at h2 h3
        refine ⟨?_, by simpa using h2, by simpa using h3⟩
        rw [seq_prec_down] at h1 ⊢
        rw [← hpat k (by omega) (by omega)]
        exact h1
      · rintro ⟨h1, h2, h3⟩
        simp only [Finset.mem_Icc] at h2 h3
        refine ⟨?_, by simpa using h2, by simpa using h3⟩
        rw [seq_prec_down] at h1 ⊢
        rw [hpat k (by omega) (by omega)]
        exact h1
  have herr : ∀ a : ℕ, j ≤ a → winErr n h p π₁ (Finset.Icc a (j + p)) =
      winErr n h p π₂ (Finset.Icc a (j + p)) := by
    intro a ha
    funext τ
    unfold winErr
    rw [hwin a ha]
  unfold errBlock winCoeff
  rw [hmin, herr j le_rfl, herr (j + 1) (by omega)]

