-- Prove2me | solution 1 for OrderTrotter.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:16:46.714582+00:00
-- url     : https://prove2.me/submissions/2539bcb1-dd15-4c4a-ae00-66a1995eb302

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


namespace T1Aux

open L2Aux
open scoped List

/-! ### Rotating the qubits -/

/-- Rotation of the qubit positions by `m`. -/
def rot (n m : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.addRight (⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1))

lemma rot_val (n m : ℕ) (q : Fin (n + 1)) (h : (q : ℕ) + m ≤ n) : ((rot n m q : Fin (n + 1)) : ℕ) = q + m := by
  simp only [rot, Equiv.coe_addRight, Fin.val_add]
  rw [Nat.mod_eq_of_lt (show m < n + 1 by omega), Nat.mod_eq_of_lt (show (q : ℕ) + m < n + 1 by omega)]

lemma rot_val' (n m : ℕ) (hm : m ≤ n) (q : Fin (n + 1)) :
    ((rot n m q : Fin (n + 1)) : ℕ) = (q + m) % (n + 1) := by
  simp only [rot, Equiv.coe_addRight, Fin.val_add]
  rw [Nat.mod_eq_of_lt (show m < n + 1 by omega)]

/-- Relabelling of basis states: `(relab x) q = x (rot q)`. -/
def relab (n m : ℕ) : Qubits n ≃ Qubits n := Equiv.arrowCongr (rot n m).symm (Equiv.refl (Fin 2))

lemma relab_apply (n m : ℕ) (x : Qubits n) (q : Fin (n + 1)) : relab n m x q = x (rot n m q) := by
  simp [relab, Equiv.arrowCongr_apply]

lemma embedMat_relab (n m i : ℕ) (B : QMat 2) (hi : 1 ≤ i) (him : i + m ≤ n) :
    (embedMat n 2 i B).submatrix (relab n m) (relab n m) = embedMat n 2 (i + m) B := by
  ext x y
  simp only [Matrix.submatrix_apply, embedMat, Matrix.of_apply]
  have hbits : ∀ (z : Qubits n) (t : Fin 2), bit (relab n m z) (i - 1 + t) = bit z (i + m - 1 + t) := by
    intro z t
    have ht := t.isLt
    unfold bit
    rw [dif_pos (show i - 1 + (t : ℕ) < n + 1 by omega), dif_pos (show i + m - 1 + (t : ℕ) < n + 1 by omega),
      relab_apply]
    congr 1
    apply Fin.ext
    rw [rot_val n m _ (by simp; omega)]
    simp only
    omega
  have hcond : (∀ q : Fin (n + 1), ((q : ℕ) + 1 < i ∨ i + 2 ≤ (q : ℕ) + 1) →
      relab n m x q = relab n m y q) ↔
      (∀ q : Fin (n + 1), ((q : ℕ) + 1 < i + m ∨ i + m + 2 ≤ (q : ℕ) + 1) → x q = y q) := by
    constructor
    · intro H q' hq'
      have := H ((rot n m).symm q')
      rw [relab_apply, relab_apply, Equiv.apply_symm_apply] at this
      apply this
      by_contra hc
      push Not at hc
      -- the preimage lies in the window, so q' does too
      have hv : (((rot n m).symm q' : Fin (n + 1)) : ℕ) + m ≤ n := by omega
      have := rot_val n m ((rot n m).symm q') hv
      rw [Equiv.apply_symm_apply] at this
      omega
    · intro H q hq
      rw [relab_apply, relab_apply]
      apply H
      have hv := rot_val' n m (by omega) q
      by_contra hc
      push Not at hc
      have hq' := q.isLt
      rcases Nat.lt_or_ge ((q : ℕ) + m) (n + 1) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · have : ((q : ℕ) + m) % (n + 1) = (q : ℕ) + m - (n + 1) := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hv
        omega
  by_cases hc : ∀ q : Fin (n + 1), ((q : ℕ) + 1 < i ∨ i + 2 ≤ (q : ℕ) + 1) →
      relab n m x q = relab n m y q
  · rw [if_pos hc, if_pos (hcond.mp hc)]
    congr 1
    · funext t; exact hbits x t
    · funext t; exact hbits y t
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]

/-! ### Conjugation by the permutation unitary -/

noncomputable def Pm (n m : ℕ) : Matrix (Qubits n) (Qubits n) ℂ := (relab n m).toPEquiv.toMatrix

noncomputable def Pm' (n m : ℕ) : Matrix (Qubits n) (Qubits n) ℂ := (relab n m).symm.toPEquiv.toMatrix

lemma conj_mat (n m : ℕ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    Pm n m * M * Pm' n m = M.submatrix (relab n m) (relab n m) := by
  unfold Pm Pm'
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
  rfl

lemma conj_mat' (n m : ℕ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    Pm' n m * M * Pm n m = M.submatrix (relab n m).symm (relab n m).symm := by
  unfold Pm Pm'
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

lemma Pm_mul (n m : ℕ) : Pm n m * Pm' n m = 1 := by
  have := conj_mat n m 1
  rw [Matrix.mul_one, Matrix.submatrix_one_equiv] at this
  exact this

lemma Pm'_mul (n m : ℕ) : Pm' n m * Pm n m = 1 := by
  have := conj_mat' n m 1
  rw [Matrix.mul_one, Matrix.submatrix_one_equiv] at this
  exact this

lemma star_Pm (n m : ℕ) : star (Pm n m) = Pm' n m := by
  ext x y
  simp only [Pm, Pm', Matrix.star_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases hxy : relab n m y = x
  · rw [if_pos hxy, if_pos (by rw [← hxy, Equiv.symm_apply_apply]), star_one]
  · rw [if_neg hxy, if_neg (by intro h; apply hxy; rw [← h, Equiv.apply_symm_apply]), star_zero]

noncomputable def Uo (n m : ℕ) : Op n := Matrix.toEuclideanCLM (𝕜 := ℂ) (Pm n m)

noncomputable def Uo' (n m : ℕ) : Op n := Matrix.toEuclideanCLM (𝕜 := ℂ) (Pm' n m)

lemma Uo_mul (n m : ℕ) : Uo n m * Uo' n m = 1 := by
  unfold Uo Uo'
  rw [← map_mul, Pm_mul, map_one]

lemma Uo'_mul (n m : ℕ) : Uo' n m * Uo n m = 1 := by
  unfold Uo Uo'
  rw [← map_mul, Pm'_mul, map_one]

lemma star_Uo (n m : ℕ) : star (Uo n m) = Uo' n m := by
  unfold Uo Uo'
  rw [← map_star, star_Pm]

lemma Uo_mem (n m : ℕ) : Uo n m ∈ unitary (Op n) := by
  rw [Unitary.mem_iff, star_Uo]
  exact ⟨Uo'_mul n m, Uo_mul n m⟩

lemma Uo'_mem (n m : ℕ) : Uo' n m ∈ unitary (Op n) := by
  rw [← star_Uo]
  exact Unitary.star_mem (Uo_mem n m)

/-- Conjugation by the rotation unitary. -/
noncomputable def Cj (n m : ℕ) (X : Op n) : Op n := Uo n m * X * Uo' n m

lemma Cj_embed (n m i : ℕ) (B : QMat 2) (hi : 1 ≤ i) (him : i + m ≤ n) :
    Cj n m (embed n 2 i B) = embed n 2 (i + m) B := by
  unfold Cj Uo Uo' embed
  rw [← map_mul, ← map_mul, conj_mat, embedMat_relab n m i B hi him]

lemma Cj_term (n m : ℕ) (h0 : TwoQubit) (i : ℕ) (hi : 1 ≤ i) (him : i + m ≤ n) :
    Cj n m (term n (fun _ => h0) i) = term n (fun _ => h0) (i + m) := by
  unfold term
  rw [if_pos ⟨hi, by omega⟩, if_pos ⟨by omega, him⟩]
  exact Cj_embed n m i h0 hi him

noncomputable def CjRing (n m : ℕ) : Op n →+* Op n where
  toFun := Cj n m
  map_one' := by unfold Cj; rw [mul_one, Uo_mul]
  map_mul' X Y := by
    unfold Cj
    calc Uo n m * (X * Y) * Uo' n m = Uo n m * X * (Uo' n m * Uo n m) * Y * Uo' n m := by
          rw [Uo'_mul, mul_one, mul_assoc (Uo n m) X Y]
      _ = Uo n m * X * Uo' n m * (Uo n m * Y * Uo' n m) := by simp only [mul_assoc]
  map_zero' := by unfold Cj; rw [mul_zero, zero_mul]
  map_add' X Y := by unfold Cj; rw [mul_add, add_mul]

lemma CjRing_apply (n m : ℕ) (X : Op n) : CjRing n m X = Cj n m X := rfl

lemma continuous_Cj (n m : ℕ) : Continuous (Cj n m) :=
  (continuous_const.mul continuous_id).mul continuous_const

lemma Cj_exp (n m : ℕ) (X : Op n) : Cj n m (NormedSpace.exp X) = NormedSpace.exp (Cj n m X) := by
  have := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (CjRing n m) (continuous_Cj n m) X
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  exact this

lemma Cj_smul (n m : ℕ) (c : ℂ) (X : Op n) : Cj n m (c • X) = c • Cj n m X := by
  unfold Cj
  rw [mul_smul_comm, smul_mul_assoc]

lemma Cj_evol (n m : ℕ) (X : Op n) (t : ℝ) : Cj n m (evol X t) = evol (Cj n m X) t := by
  unfold evol
  rw [Cj_exp, Cj_smul]

lemma norm_Cj (n m : ℕ) (X : Op n) : ‖Cj n m X‖ = ‖X‖ := by
  unfold Cj
  rw [CStarRing.norm_mul_coe_unitary (Uo n m * X) ⟨_, Uo'_mem n m⟩,
    CStarRing.norm_coe_unitary_mul ⟨_, Uo_mem n m⟩ X]

noncomputable def CjC (n m : ℕ) : Op n ≃L[ℂ] Op n :=
  { toFun := Cj n m
    invFun := fun X => Uo' n m * X * Uo n m
    map_add' := fun X Y => (CjRing n m).map_add X Y
    map_smul' := fun c X => Cj_smul n m c X
    left_inv := fun X => by
      show Uo' n m * (Uo n m * X * Uo' n m) * Uo n m = X
      calc Uo' n m * (Uo n m * X * Uo' n m) * Uo n m
          = (Uo' n m * Uo n m) * X * (Uo' n m * Uo n m) := by simp only [mul_assoc]
        _ = X := by rw [Uo'_mul, one_mul, mul_one]
    right_inv := fun X => by
      show Uo n m * (Uo' n m * X * Uo n m) * Uo' n m = X
      calc Uo n m * (Uo' n m * X * Uo n m) * Uo' n m
          = (Uo n m * Uo' n m) * X * (Uo n m * Uo' n m) := by simp only [mul_assoc]
        _ = X := by rw [Uo_mul, one_mul, mul_one]
    continuous_toFun := continuous_Cj n m
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }

noncomputable def CjL (n m : ℕ) : Op n ≃L[ℝ] Op n := (CjC n m).restrictScalars ℝ

lemma CjL_apply (n m : ℕ) (X : Op n) : CjL n m X = Cj n m X := rfl

lemma deriv_CjL (n m : ℕ) (g : ℝ → Op n) (x : ℝ) :
    deriv (fun t => CjL n m (g t)) x = CjL n m (deriv g x) := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact ((CjL n m).hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv
  · have hg' : ¬ DifferentiableAt ℝ (fun t => CjL n m (g t)) x := by
      intro hd
      apply hg
      have : DifferentiableAt ℝ ((CjL n m) ∘ g) x := hd
      exact (ContinuousLinearEquiv.comp_differentiableAt_iff (CjL n m)).mp this
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hg', map_zero]

lemma iteratedDeriv_CjL (n m : ℕ) (g : ℝ → Op n) :
    ∀ k : ℕ, iteratedDeriv k (fun t => CjL n m (g t)) = fun t => CjL n m (iteratedDeriv k g t)
  | 0 => by
      funext t
      simp only [iteratedDeriv_zero]
  | k + 1 => by
      funext x
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_CjL n m g k]
      exact deriv_CjL n m _ x

/-! ### Shifting label sequences -/

lemma map_suzukiListAux (f : ℕ → ℕ) (s : List ℕ) :
    ∀ k : ℕ, (suzukiListAux s k).map (fun g => (f g.1, g.2)) = suzukiListAux (s.map f) k
  | 0 => by
      simp only [suzukiListAux, suzuki2List, List.map_append, List.map_map, List.map_reverse]
      rfl
  | k + 1 => by
      have ih := map_suzukiListAux f s k
      have hsc : ∀ (c : ℝ) (L : GateList),
          (scaleList c L).map (fun g => (f g.1, g.2)) = scaleList c (L.map (fun g => (f g.1, g.2))) := by
        intro c L
        simp only [scaleList, List.map_map]
        rfl
      simp only [suzukiListAux, List.map_append, hsc, ih]

lemma label_mem_suzukiListAux (s : List ℕ) :
    ∀ (k : ℕ) (g : ℕ × ℝ), g ∈ suzukiListAux s k → g.1 ∈ s
  | 0, g, hg => by
      simp only [suzukiListAux, suzuki2List, List.mem_append, List.mem_map, List.mem_reverse] at hg
      rcases hg with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> exact ha
  | k + 1, g, hg => by
      have hsc : ∀ (c : ℝ) (g : ℕ × ℝ), g ∈ scaleList c (suzukiListAux s k) → g.1 ∈ s := by
        intro c g hg
        simp only [scaleList, List.mem_map] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        exact label_mem_suzukiListAux s k g' hg'
      simp only [suzukiListAux, List.mem_append] at hg
      rcases hg with ((((h | h) | h) | h) | h) <;> exact hsc _ g h

lemma mem_seq {n : ℕ} (π : Equiv.Perm (Fin n)) (x : ℕ) : x ∈ seq π ↔ 1 ≤ x ∧ x ≤ n := by
  unfold seq
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    have := (π i).isLt
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨π.symm ⟨x - 1, by omega⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    omega

lemma pair_sublist_map_add (l : List ℕ) (m x y : ℕ) :
    [x, y] <+ l.map (· + m) ↔ m ≤ x ∧ m ≤ y ∧ [x - m, y - m] <+ l := by
  rw [List.sublist_map_iff]
  constructor
  · rintro ⟨l', hl', he⟩
    match l', he with
    | [a, b], he =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      refine ⟨by omega, by omega, ?_⟩
      simpa using hl'
  · rintro ⟨hx, hy, hl⟩
    refine ⟨[x - m, y - m], hl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    omega

/-! ### Shifting a window -/

section Shift

variable {n : ℕ} (h0 : TwoQubit) (p : ℕ) (π π' : Equiv.Perm (Fin n)) (j m : ℕ)

lemma suzukiWin_shift (a : ℕ) (hj : 1 ≤ j) (ha : j ≤ a) (hjm : j + m + p ≤ n)
    (hs : ∀ i, i < p → pattern π (j + i) = pattern π' (j + m + i)) (τ : ℝ) :
    Cj n m (suzukiWin n (fun _ => h0) p π (Finset.Icc a (j + p)) τ) =
      suzukiWin n (fun _ => h0) p π' (Finset.Icc (a + m) (j + m + p)) τ := by
  unfold suzukiWin prodFormula suzukiList
  rw [keep_suzukiListAux, keep_suzukiListAux]
  set s₀ := (seq π).filter (fun x => decide (x ∈ Finset.Icc a (j + p))) with hs₀
  set s₂ := (seq π').filter (fun x => decide (x ∈ Finset.Icc (a + m) (j + m + p))) with hs₂
  set K := p / 2 - 1
  rw [← CjRing_apply, map_list_prod, List.map_map]
  have hL : ∀ g ∈ suzukiListAux s₀ K, (⇑(CjRing n m) ∘ gate (term n (fun _ => h0)) τ) g =
      gate (term n (fun _ => h0)) τ (g.1 + m, g.2) := by
    intro g hg
    have hg1 := label_mem_suzukiListAux s₀ K g hg
    rw [hs₀, List.mem_filter] at hg1
    have hw := hg1.2
    simp only [decide_eq_true_eq, Finset.mem_Icc] at hw
    simp only [Function.comp, CjRing_apply, gate]
    rw [Cj_evol, Cj_term n m h0 g.1 (by omega) (by omega)]
  rw [List.map_congr_left hL]
  rw [show (suzukiListAux s₀ K).map (fun g => gate (term n (fun _ => h0)) τ (g.1 + m, g.2)) =
      ((suzukiListAux s₀ K).map (fun g => (g.1 + m, g.2))).map (gate (term n (fun _ => h0)) τ) by
    rw [List.map_map]; rfl]
  rw [map_suzukiListAux (· + m) s₀ K]
  have hnd₁ : (s₀.map (· + m)).Nodup :=
    List.Nodup.map (add_left_injective m) ((seq_nodup π).filter _)
  have hnd₂ : s₂.Nodup := (seq_nodup π').filter _
  have hmem₁ : ∀ x, x ∈ s₀.map (· + m) ↔ a + m ≤ x ∧ x ≤ j + m + p := by
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hs₀, List.mem_filter] at hy
      have := hy.2
      simp only [decide_eq_true_eq, Finset.mem_Icc] at this
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨x - m, ?_, by omega⟩
      rw [hs₀, List.mem_filter, mem_seq]
      simp only [decide_eq_true_eq, Finset.mem_Icc]
      omega
  have hmem₂ : ∀ x, x ∈ s₂ ↔ a + m ≤ x ∧ x ≤ j + m + p := by
    intro x
    rw [hs₂, List.mem_filter, mem_seq]
    simp only [decide_eq_true_eq, Finset.mem_Icc]
    omega
  have hperm : (s₀.map (· + m)).Perm s₂ :=
    (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr (fun x => by rw [hmem₁, hmem₂])
  have hpat : ∀ t, a + m ≤ t → t + 1 ≤ j + m + p → pattern π (t - m) = pattern π' t := by
    intro t ht1 ht2
    have := hs (t - m - j) (by omega)
    rw [show j + (t - m - j) = t - m by omega, show j + m + (t - m - j) = t by omega] at this
    exact this
  have hsame : SamePrec (s₀.map (· + m)) s₂ := by
    intro t
    rw [pair_sublist_map_add, pair_sublist_map_add, hs₀, hs₂, pair_sublist_filter,
      pair_sublist_filter, pair_sublist_filter, pair_sublist_filter]
    simp only [decide_eq_true_eq, Finset.mem_Icc]
    constructor
    · constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rw [show t + 1 - m = t - m + 1 by omega, seq_prec_up] at h3
        refine ⟨?_, by omega, by omega⟩
        rw [seq_prec_up, ← hpat t (by omega) (by omega)]
        exact h3
      · rintro ⟨h3, h4, h5⟩
        refine ⟨by omega, by omega, ?_, by omega, by omega⟩
        rw [show t + 1 - m = t - m + 1 by omega, seq_prec_up, hpat t (by omega) (by omega)]
        rw [seq_prec_up] at h3
        exact h3
    · constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rw [show t + 1 - m = t - m + 1 by omega, seq_prec_down] at h3
        refine ⟨?_, by omega, by omega⟩
        rw [seq_prec_down, ← hpat t (by omega) (by omega)]
        refine ⟨by omega, by omega, h3.2.2⟩
      · rintro ⟨h3, h4, h5⟩
        refine ⟨by omega, by omega, ?_, by omega, by omega⟩
        rw [show t + 1 - m = t - m + 1 by omega, seq_prec_down, hpat t (by omega) (by omega)]
        rw [seq_prec_down] at h3
        refine ⟨by omega, by omega, h3.2.2⟩
  rw [← scaleList_one (suzukiListAux (s₀.map (· + m)) K), ← scaleList_one (suzukiListAux s₂ K)]
  exact suzukiAux_congr (gate (term n (fun _ => h0)) τ)
    (fun a b hab x y => evol_comm n (fun _ => h0) a b hab _ _) _ _ hnd₁ hnd₂ hperm hsame K 1

lemma Hwin_shift (a : ℕ) (hj : 1 ≤ j) (ha : j ≤ a) (hjm : j + m + p ≤ n) :
    Cj n m (Hwin n (fun _ => h0) (Finset.Icc a (j + p))) =
      Hwin n (fun _ => h0) (Finset.Icc (a + m) (j + m + p)) := by
  unfold Hwin
  rw [← CjRing_apply, map_sum]
  rw [Finset.sum_congr rfl (fun i hi => by
    simp only [Finset.mem_Icc] at hi
    rw [CjRing_apply, Cj_term n m h0 i (by omega) (by omega)])]
  rw [show j + m + p = j + p + m by omega, ← Finset.map_add_right_Icc, Finset.sum_map]
  rfl

lemma winErr_shift (a : ℕ) (hj : 1 ≤ j) (ha : j ≤ a) (hjm : j + m + p ≤ n)
    (hs : ∀ i, i < p → pattern π (j + i) = pattern π' (j + m + i)) :
    (fun τ => CjL n m (winErr n (fun _ => h0) p π (Finset.Icc a (j + p)) τ)) =
      winErr n (fun _ => h0) p π' (Finset.Icc (a + m) (j + m + p)) := by
  funext τ
  rw [CjL_apply]
  unfold winErr
  rw [show Cj n m (evol (Hwin n (fun _ => h0) (Finset.Icc a (j + p))) τ -
      suzukiWin n (fun _ => h0) p π (Finset.Icc a (j + p)) τ) =
      Cj n m (evol (Hwin n (fun _ => h0) (Finset.Icc a (j + p))) τ) -
      Cj n m (suzukiWin n (fun _ => h0) p π (Finset.Icc a (j + p)) τ) by
    unfold Cj; rw [mul_sub, sub_mul]]
  rw [Cj_evol, Hwin_shift h0 p j m a hj ha hjm, suzukiWin_shift h0 p π π' j m a hj ha hjm hs]

lemma errBlock_shift (hj : 1 ≤ j) (hjm : j + m + p ≤ n)
    (hs : ∀ i, i < p → pattern π (j + i) = pattern π' (j + m + i)) :
    errBlock n (fun _ => h0) p π' (j + m) = CjL n m (errBlock n (fun _ => h0) p π j) := by
  unfold errBlock winCoeff
  rw [min_eq_left (show j + p ≤ n by omega), min_eq_left (show j + m + p ≤ n by omega)]
  rw [← winErr_shift h0 p π π' j m j hj le_rfl hjm hs]
  rw [show j + m + 1 = j + 1 + m by omega,
    ← winErr_shift h0 p π π' j m (j + 1) hj (by omega) hjm hs]
  rw [iteratedDeriv_CjL, iteratedDeriv_CjL]
  simp only
  rw [map_sub, map_smul, map_smul]

lemma norm_errBlock_shift (hj : 1 ≤ j) (hjm : j + m + p ≤ n)
    (hs : ∀ i, i < p → pattern π (j + i) = pattern π' (j + m + i)) :
    ‖errBlock n (fun _ => h0) p π' (j + m)‖ = ‖errBlock n (fun _ => h0) p π j‖ := by
  rw [errBlock_shift h0 p π π' j m hj hjm hs, CjL_apply, norm_Cj]

end Shift

/-- Two windows with the same local pattern have error blocks of the same norm. -/
lemma norm_errBlock_eq {n : ℕ} (h0 : TwoQubit) (p : ℕ) (π₁ π₂ : Equiv.Perm (Fin n)) (j₁ j₂ : ℕ)
    (h1 : 1 ≤ j₁) (h1' : j₁ + p ≤ n) (h2 : 1 ≤ j₂) (h2' : j₂ + p ≤ n)
    (hsub : substr (pattern π₁) j₁ p = substr (pattern π₂) j₂ p) :
    ‖errBlock n (fun _ => h0) p π₁ j₁‖ = ‖errBlock n (fun _ => h0) p π₂ j₂‖ := by
  have hpt : ∀ i, i < p → pattern π₁ (j₁ + i) = pattern π₂ (j₂ + i) := by
    intro i hi
    have := congrFun hsub ⟨i, hi⟩
    simpa [substr] using this
  rcases le_total j₁ j₂ with hle | hle
  · have e : j₂ = j₁ + (j₂ - j₁) := by omega
    have hs : ∀ i, i < p → pattern π₁ (j₁ + i) = pattern π₂ (j₁ + (j₂ - j₁) + i) := by
      intro i hi
      rw [← e]
      exact hpt i hi
    have := norm_errBlock_shift h0 p π₁ π₂ j₁ (j₂ - j₁) h1 (by omega) hs
    rw [← e] at this
    exact this.symm
  · have e : j₁ = j₂ + (j₁ - j₂) := by omega
    have hs : ∀ i, i < p → pattern π₂ (j₂ + i) = pattern π₁ (j₂ + (j₁ - j₂) + i) := by
      intro i hi
      rw [← e]
      exact (hpt i hi).symm
    have := norm_errBlock_shift h0 p π₂ π₁ j₂ (j₁ - j₂) h2 (by omega) hs
    rw [← e] at this
    exact this

end T1Aux


namespace L5Aux

open L2Aux T1Aux
open scoped List

/-! ### `embedMat` is an algebra homomorphism -/

section Emb

variable (n s j : ℕ)

/-- Insert the window configuration `w` into the state `x`. -/
def ins (x : Qubits n) (w : Fin s → Fin 2) : Qubits n := fun i =>
  if h : j ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < j + s then w ⟨(i : ℕ) + 1 - j, by omega⟩ else x i

lemma ins_out (x : Qubits n) (w : Fin s → Fin 2) (i : Fin (n + 1))
    (hi : (i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) : ins n s j x w i = x i := by
  unfold ins
  rw [dif_neg (by omega)]

lemma bit_ins (hj : 1 ≤ j) (hjs : j - 1 + s ≤ n + 1) (x : Qubits n) (w : Fin s → Fin 2) :
    (fun t : Fin s => bit (ins n s j x w) (j - 1 + t)) = w := by
  funext t
  have ht := t.isLt
  unfold bit
  rw [dif_pos (by omega)]
  unfold ins
  rw [dif_pos (by simp only; omega)]
  congr 1
  apply Fin.ext
  simp only
  omega

lemma ins_bits (hj : 1 ≤ j) (hjs : j - 1 + s ≤ n + 1) (x z : Qubits n)
    (hz : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → x i = z i) :
    ins n s j x (fun t : Fin s => bit z (j - 1 + t)) = z := by
  funext i
  unfold ins
  by_cases hw : j ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < j + s
  · rw [dif_pos hw]
    unfold bit
    dsimp only
    rw [dif_pos (by omega)]
    congr 1
    apply Fin.ext
    simp only
    omega
  · rw [dif_neg hw]
    exact hz i (by omega)

lemma embedMat_mul (hj : 1 ≤ j) (hjs : j - 1 + s ≤ n + 1) (A B : QMat s) :
    embedMat n s j A * embedMat n s j B = embedMat n s j (A * B) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, embedMat, Matrix.of_apply]
  by_cases hxy : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → x i = y i
  · rw [if_pos hxy]
    -- restrict the sum to states agreeing with `x` outside the window
    have hsub : ∀ z ∈ (Finset.univ : Finset (Qubits n)), z ∉ Finset.univ.image (ins n s j x) →
        (if ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → x i = z i then
          A (fun t => bit x (j - 1 + t)) (fun t => bit z (j - 1 + t)) else 0) *
        (if ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → z i = y i then
          B (fun t => bit z (j - 1 + t)) (fun t => bit y (j - 1 + t)) else 0) = 0 := by
      intro z _ hz
      by_cases hxz : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → x i = z i
      · exfalso
        apply hz
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, ins_bits n s j hj hjs x z hxz⟩
      · rw [if_neg hxz, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub]
    have hinj : Set.InjOn (ins n s j x) (Finset.univ : Finset (Fin s → Fin 2)) := by
      intro w _ w' _ hww
      have := congrArg (fun z => fun t : Fin s => bit z (j - 1 + t)) hww
      simp only [bit_ins n s j hj hjs] at this
      exact this
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro w _
    have h1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → x i = ins n s j x w i :=
      fun i hi => (ins_out n s j x w i hi).symm
    have h2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → ins n s j x w i = y i :=
      fun i hi => (ins_out n s j x w i hi).trans (hxy i hi)
    rw [if_pos h1, if_pos h2, bit_ins n s j hj hjs]
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → x i = z i
    · have hzy : ¬ (∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → z i = y i) :=
        fun hzy => hxy (fun i hi => (hxz i hi).trans (hzy i hi))
      rw [if_neg hzy, mul_zero]
    · rw [if_neg hxz, zero_mul]

lemma embedMat_one (hj : 1 ≤ j) (hjs : j - 1 + s ≤ n + 1) :
    embedMat n s j (1 : QMat s) = 1 := by
  classical
  ext x y
  simp only [embedMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]
  · rw [if_neg hxy]
    by_cases hout : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) → x i = y i
    · rw [if_pos hout, if_neg]
      intro hb
      apply hxy
      have := ins_bits n s j hj hjs x y hout
      rw [← hb, ins_bits n s j hj hjs x x (fun _ _ => rfl)] at this
      exact this
    · rw [if_neg hout]

lemma embedMat_add (A B : QMat s) : embedMat n s j (A + B) = embedMat n s j A + embedMat n s j B := by
  ext x y
  simp only [embedMat, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma embedMat_smul (c : ℂ) (A : QMat s) : embedMat n s j (c • A) = c • embedMat n s j A := by
  ext x y
  simp only [embedMat, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

lemma embedMat_injective (hj : 1 ≤ j) (hjs : j - 1 + s ≤ n + 1) (A B : QMat s)
    (h : embedMat n s j A = embedMat n s j B) : A = B := by
  ext w w'
  have := congrFun (congrFun h (ins n s j (fun _ => 0) w)) (ins n s j (fun _ => 0) w')
  simp only [embedMat, Matrix.of_apply] at this
  have hout : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + s ≤ (i : ℕ) + 1) →
      ins n s j (fun _ => 0) w i = ins n s j (fun _ => 0) w' i := by
    intro i hi
    rw [ins_out n s j _ w i hi, ins_out n s j _ w' i hi]
  rw [if_pos hout, if_pos hout, bit_ins n s j hj hjs, bit_ins n s j hj hjs] at this
  exact this

end Emb

/-! ### Nesting a 2-qubit embedding inside a block -/

lemma embedMat_nest (n p j i : ℕ) (B : QMat 2) (hj : 1 ≤ j) (hjp : j + p ≤ n) (hi1 : j ≤ i)
    (hi2 : i ≤ j + p) :
    embedMat n (p + 2) j (embedMat (p + 1) 2 (i + 1 - j) B) = embedMat n 2 i B := by
  ext x y
  simp only [embedMat, Matrix.of_apply]
  have hbits : ∀ z : Qubits n,
      (fun u : Fin 2 => bit (fun t : Fin (p + 2) => bit z (j - 1 + t)) (i + 1 - j - 1 + u)) =
        (fun u : Fin 2 => bit z (i - 1 + u)) := by
    intro z
    funext u
    have hu := u.isLt
    unfold bit
    rw [dif_pos (show i + 1 - j - 1 + (u : ℕ) < p + 1 + 1 by omega)]
    dsimp only
    rw [dif_pos (show j - 1 + (i + 1 - j - 1 + (u : ℕ)) < n + 1 by omega),
      dif_pos (show i - 1 + (u : ℕ) < n + 1 by omega)]
    congr 1
    apply Fin.ext
    simp only
    omega
  have hcond : ((∀ q : Fin (n + 1), ((q : ℕ) + 1 < j ∨ j + (p + 2) ≤ (q : ℕ) + 1) → x q = y q) ∧
      (∀ t : Fin (p + 1 + 1), ((t : ℕ) + 1 < i + 1 - j ∨ i + 1 - j + 2 ≤ (t : ℕ) + 1) →
        bit x (j - 1 + t) = bit y (j - 1 + t))) ↔
      (∀ q : Fin (n + 1), ((q : ℕ) + 1 < i ∨ i + 2 ≤ (q : ℕ) + 1) → x q = y q) := by
    constructor
    · rintro ⟨hA, hB⟩ q hq
      by_cases hout : (q : ℕ) + 1 < j ∨ j + (p + 2) ≤ (q : ℕ) + 1
      · exact hA q hout
      · have hq' := q.isLt
        have := hB ⟨(q : ℕ) + 1 - j, by omega⟩ (by simp only; omega)
        simp only at this
        unfold bit at this
        rw [dif_pos (by omega), dif_pos (by omega)] at this
        have e : (⟨j - 1 + ((q : ℕ) + 1 - j), by omega⟩ : Fin (n + 1)) = q := by
          apply Fin.ext; simp only; omega
        rw [e] at this
        exact this
    · intro hC
      refine ⟨fun q hq => hC q (by omega), fun t ht => ?_⟩
      have htl := t.isLt
      unfold bit
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact hC _ (by simp only; omega)
  by_cases hA : ∀ q : Fin (n + 1), ((q : ℕ) + 1 < j ∨ j + (p + 2) ≤ (q : ℕ) + 1) → x q = y q
  · rw [if_pos hA]
    by_cases hB : ∀ t : Fin (p + 1 + 1), ((t : ℕ) + 1 < i + 1 - j ∨ i + 1 - j + 2 ≤ (t : ℕ) + 1) →
        bit x (j - 1 + t) = bit y (j - 1 + t)
    · rw [if_pos hB, if_pos (hcond.mp ⟨hA, hB⟩), hbits x, hbits y]
    · rw [if_neg hB, if_neg (fun hC => hB (hcond.mpr hC).2)]
  · rw [if_neg hA, if_neg (fun hC => hA (hcond.mpr hC).1)]

/-! ### Shifting a block -/

lemma embedMat_relab_gen (n m i s : ℕ) (B : QMat s) (hi : 1 ≤ i) (hs : 1 ≤ s) (him : i + m + s ≤ n + 2) :
    (embedMat n s i B).submatrix (relab n m) (relab n m) = embedMat n s (i + m) B := by
  ext x y
  simp only [Matrix.submatrix_apply, embedMat, Matrix.of_apply]
  have hbits : ∀ (z : Qubits n) (t : Fin s), bit (relab n m z) (i - 1 + t) = bit z (i + m - 1 + t) := by
    intro z t
    have ht := t.isLt
    unfold bit
    rw [dif_pos (show i - 1 + (t : ℕ) < n + 1 by omega), dif_pos (show i + m - 1 + (t : ℕ) < n + 1 by omega),
      relab_apply]
    congr 1
    apply Fin.ext
    rw [rot_val n m _ (by simp; omega)]
    simp only
    omega
  have hcond : (∀ q : Fin (n + 1), ((q : ℕ) + 1 < i ∨ i + s ≤ (q : ℕ) + 1) →
      relab n m x q = relab n m y q) ↔
      (∀ q : Fin (n + 1), ((q : ℕ) + 1 < i + m ∨ i + m + s ≤ (q : ℕ) + 1) → x q = y q) := by
    constructor
    · intro H q' hq'
      have := H ((rot n m).symm q')
      rw [relab_apply, relab_apply, Equiv.apply_symm_apply] at this
      apply this
      by_contra hc
      push Not at hc
      have hv : (((rot n m).symm q' : Fin (n + 1)) : ℕ) + m ≤ n := by omega
      have := rot_val n m ((rot n m).symm q') hv
      rw [Equiv.apply_symm_apply] at this
      omega
    · intro H q hq
      rw [relab_apply, relab_apply]
      apply H
      have hv := rot_val' n m (by omega) q
      by_contra hc
      push Not at hc
      have hq' := q.isLt
      rcases Nat.lt_or_ge ((q : ℕ) + m) (n + 1) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · have : ((q : ℕ) + m) % (n + 1) = (q : ℕ) + m - (n + 1) := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hv
        omega
  by_cases hc : ∀ q : Fin (n + 1), ((q : ℕ) + 1 < i ∨ i + s ≤ (q : ℕ) + 1) →
      relab n m x q = relab n m y q
  · rw [if_pos hc, if_pos (hcond.mp hc)]
    congr 1
    · funext t; exact hbits x t
    · funext t; exact hbits y t
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]

lemma Cj_embed_gen (n m i s : ℕ) (B : QMat s) (hi : 1 ≤ i) (hs : 1 ≤ s) (him : i + m + s ≤ n + 2) :
    Cj n m (embed n s i B) = embed n s (i + m) B := by
  unfold Cj Uo Uo' embed
  rw [← map_mul, ← map_mul, conj_mat, embedMat_relab_gen n m i s B hi hs him]

/-! ### The block embedding as a map of operator algebras -/

section Phi

variable (n p j : ℕ)

/-- `X ↦ I ⊗ X ⊗ I` with `X` on the qubits `j, …, j+p+1`. -/
noncomputable def Phi (X : Op (p + 1)) : Op n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n (p + 2) j (Matrix.toEuclideanCLM (𝕜 := ℂ).symm X))

lemma Phi_mul (hj : 1 ≤ j) (hjp : j + p ≤ n) (X Y : Op (p + 1)) :
    Phi n p j (X * Y) = Phi n p j X * Phi n p j Y := by
  unfold Phi
  rw [show Matrix.toEuclideanCLM (𝕜 := ℂ).symm (X * Y) =
      Matrix.toEuclideanCLM (𝕜 := ℂ).symm X * Matrix.toEuclideanCLM (𝕜 := ℂ).symm Y from map_mul _ X Y]
  rw [← embedMat_mul n (p + 2) j hj (by omega), map_mul]

lemma Phi_one (hj : 1 ≤ j) (hjp : j + p ≤ n) : Phi n p j 1 = 1 := by
  unfold Phi
  rw [map_one, embedMat_one n (p + 2) j hj (by omega), map_one]

lemma Phi_add (X Y : Op (p + 1)) : Phi n p j (X + Y) = Phi n p j X + Phi n p j Y := by
  unfold Phi
  rw [map_add, embedMat_add, map_add]

lemma Phi_smul (c : ℂ) (X : Op (p + 1)) : Phi n p j (c • X) = c • Phi n p j X := by
  unfold Phi
  rw [map_smul, embedMat_smul, map_smul]

lemma Phi_injective (hj : 1 ≤ j) (hjp : j + p ≤ n) : Function.Injective (Phi n p j) := by
  intro X Y hXY
  unfold Phi at hXY
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)).injective hXY
  have h2 := embedMat_injective n (p + 2) j hj (by omega) _ _ h1
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits (p + 1))).symm.injective h2

noncomputable def PhiLin : Op (p + 1) →ₗ[ℂ] Op n where
  toFun := Phi n p j
  map_add' := Phi_add n p j
  map_smul' := Phi_smul n p j

lemma continuous_Phi : Continuous (Phi n p j) :=
  LinearMap.continuous_of_finiteDimensional (PhiLin n p j)

noncomputable def PhiRing (hj : 1 ≤ j) (hjp : j + p ≤ n) : Op (p + 1) →+* Op n where
  toFun := Phi n p j
  map_one' := Phi_one n p j hj hjp
  map_mul' := Phi_mul n p j hj hjp
  map_zero' := (PhiLin n p j).map_zero
  map_add' := Phi_add n p j

lemma Phi_exp (hj : 1 ≤ j) (hjp : j + p ≤ n) (X : Op (p + 1)) :
    Phi n p j (NormedSpace.exp X) = NormedSpace.exp (Phi n p j X) := by
  have := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (PhiRing n p j hj hjp) (continuous_Phi n p j) X
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  exact this

lemma Phi_evol (hj : 1 ≤ j) (hjp : j + p ≤ n) (X : Op (p + 1)) (t : ℝ) :
    Phi n p j (evol X t) = evol (Phi n p j X) t := by
  unfold evol
  rw [Phi_exp n p j hj hjp, Phi_smul]

lemma Phi_sum {ι : Type*} (S : Finset ι) (f : ι → Op (p + 1)) :
    Phi n p j (∑ i ∈ S, f i) = ∑ i ∈ S, Phi n p j (f i) :=
  map_sum (PhiLin n p j) f S

lemma Phi_list_prod (hj : 1 ≤ j) (hjp : j + p ≤ n) (l : List (Op (p + 1))) :
    Phi n p j l.prod = (l.map (Phi n p j)).prod :=
  map_list_prod (PhiRing n p j hj hjp) l

noncomputable def PhiL : Op (p + 1) →L[ℝ] Op n :=
  LinearMap.toContinuousLinearMap ((PhiLin n p j).restrictScalars ℝ)

lemma PhiL_apply (X : Op (p + 1)) : PhiL n p j X = Phi n p j X := rfl

lemma exists_left_inv (hj : 1 ≤ j) (hjp : j + p ≤ n) :
    ∃ g : Op n →L[ℝ] Op (p + 1), ∀ X, g (PhiL n p j X) = X := by
  have hker : LinearMap.ker ((PhiLin n p j).restrictScalars ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Phi_injective n p j hj hjp
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toContinuousLinearMap g, fun X => ?_⟩
  have := LinearMap.congr_fun hg X
  exact this

lemma deriv_PhiL (hj : 1 ≤ j) (hjp : j + p ≤ n) (f : ℝ → Op (p + 1)) (x : ℝ) :
    deriv (fun t => PhiL n p j (f t)) x = PhiL n p j (deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact ((PhiL n p j).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hf' : ¬ DifferentiableAt ℝ (fun t => PhiL n p j (f t)) x := by
      intro hd
      apply hf
      obtain ⟨g, hg⟩ := exists_left_inv n p j hj hjp
      have h2 : DifferentiableAt ℝ (fun t => g (PhiL n p j (f t))) x :=
        g.differentiableAt.comp x hd
      simp only [hg] at h2
      exact h2
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf', map_zero]

lemma iteratedDeriv_PhiL (hj : 1 ≤ j) (hjp : j + p ≤ n) (f : ℝ → Op (p + 1)) :
    ∀ k : ℕ, iteratedDeriv k (fun t => PhiL n p j (f t)) = fun t => PhiL n p j (iteratedDeriv k f t)
  | 0 => by
      funext t
      simp only [iteratedDeriv_zero]
  | k + 1 => by
      funext x
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_PhiL hj hjp f k]
      exact deriv_PhiL n p j hj hjp _ x

lemma Phi_term (h0 : TwoQubit) (hj : 1 ≤ j) (hjp : j + p ≤ n) (i : ℕ) (hi1 : j ≤ i) (hi2 : i ≤ j + p) :
    Phi n p j (term (p + 1) (fun _ => h0) (i + 1 - j)) = term n (fun _ => h0) i := by
  unfold term
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
  unfold Phi embed
  rw [StarAlgEquiv.symm_apply_apply]
  simp only
  rw [embedMat_nest n p j i h0 hj hjp hi1 hi2]

/-- The window error, written on the block of qubits `j, …, j+p+1`. -/
noncomputable def Gsm (h0 : TwoQubit) (π : Equiv.Perm (Fin n)) (a : ℕ) (τ : ℝ) : Op (p + 1) :=
  evol (∑ i ∈ Finset.Icc a (j + p), term (p + 1) (fun _ => h0) (i + 1 - j)) τ -
    prodFormula (fun l => term (p + 1) (fun _ => h0) (l + 1 - j))
      (keep (· ∈ Finset.Icc a (j + p)) (suzukiList p (seq π))) τ

lemma winErr_local (h0 : TwoQubit) (π : Equiv.Perm (Fin n)) (hj : 1 ≤ j) (hjp : j + p ≤ n)
    (a : ℕ) (ha : j ≤ a) :
    (fun τ => PhiL n p j (Gsm n p j h0 π a τ)) =
      winErr n (fun _ => h0) p π (Finset.Icc a (j + p)) := by
  funext τ
  rw [PhiL_apply]
  unfold Gsm winErr suzukiWin
  rw [show Phi n p j (evol (∑ i ∈ Finset.Icc a (j + p), term (p + 1) (fun _ => h0) (i + 1 - j)) τ -
      prodFormula (fun l => term (p + 1) (fun _ => h0) (l + 1 - j))
        (keep (· ∈ Finset.Icc a (j + p)) (suzukiList p (seq π))) τ) =
      Phi n p j (evol (∑ i ∈ Finset.Icc a (j + p), term (p + 1) (fun _ => h0) (i + 1 - j)) τ) -
      Phi n p j (prodFormula (fun l => term (p + 1) (fun _ => h0) (l + 1 - j))
        (keep (· ∈ Finset.Icc a (j + p)) (suzukiList p (seq π))) τ) from
      (PhiLin n p j).map_sub _ _]
  rw [Phi_evol n p j hj hjp, Phi_sum]
  have hsum : ∑ i ∈ Finset.Icc a (j + p), Phi n p j (term (p + 1) (fun _ => h0) (i + 1 - j)) =
      Hwin n (fun _ => h0) (Finset.Icc a (j + p)) := by
    unfold Hwin
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Icc] at hi
    exact Phi_term n p j h0 hj hjp i (by omega) (by omega)
  rw [hsum]
  congr 1
  unfold prodFormula
  rw [Phi_list_prod n p j hj hjp, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  have hg1 := (List.mem_filter.mp hg).2
  simp only [decide_eq_true_eq, Finset.mem_Icc] at hg1
  simp only [Function.comp, gate]
  rw [Phi_evol n p j hj hjp, Phi_term n p j h0 hj hjp g.1 (by omega) (by omega)]

lemma errBlock_local (h0 : TwoQubit) (π : Equiv.Perm (Fin n)) (hj : 1 ≤ j) (hjp : j + p ≤ n) :
    ∃ B : QMat (p + 2), errBlock n (fun _ => h0) p π j = embed n (p + 2) j B := by
  unfold errBlock winCoeff
  rw [min_eq_left hjp]
  rw [← winErr_local n p j h0 π hj hjp j le_rfl, ← winErr_local n p j h0 π hj hjp (j + 1) (by omega)]
  rw [iteratedDeriv_PhiL n p j hj hjp, iteratedDeriv_PhiL n p j hj hjp]
  simp only
  rw [← map_smul, ← map_smul, ← map_sub]
  exact ⟨_, rfl⟩

end Phi

end L5Aux

open L5Aux T1Aux in
/-- Lemma 5 (arXiv:2610.03672v1, p. 7). -/
theorem solution (n : ℕ) (h0 : TwoQubit) (hh : h0.IsHermitian) (p : ℕ) (hp : Even p)
    (hp2 : 2 ≤ p) (π : Equiv.Perm (Fin n)) (j k : ℕ) (hj : 1 ≤ j) (hjp : j + p ≤ n)
    (hk : 1 ≤ k) (hkp : k + p ≤ n) (hc : ∀ i : Fin p, pattern π (j + i) = pattern π (k + i)) :
    ∃ B : QMat (p + 2),
      errBlock n (fun _ => h0) p π j = embed n (p + 2) j B ∧
      errBlock n (fun _ => h0) p π k = embed n (p + 2) k B := by
  rcases le_total j k with hle | hle
  · obtain ⟨B, hB⟩ := errBlock_local n p j h0 π hj hjp
    refine ⟨B, hB, ?_⟩
    have hs : ∀ i, i < p → pattern π (j + i) = pattern π (j + (k - j) + i) := by
      intro i hi
      rw [show j + (k - j) = k by omega]
      exact hc ⟨i, hi⟩
    have := errBlock_shift h0 p π π j (k - j) hj (by omega) hs
    rw [show j + (k - j) = k by omega] at this
    rw [this, CjL_apply, hB, Cj_embed_gen n (k - j) j (p + 2) B hj (by omega) (by omega),
      show j + (k - j) = k by omega]
  · obtain ⟨B, hB⟩ := errBlock_local n p k h0 π hk hkp
    refine ⟨B, ?_, hB⟩
    have hs : ∀ i, i < p → pattern π (k + i) = pattern π (k + (j - k) + i) := by
      intro i hi
      rw [show k + (j - k) = j by omega]
      exact (hc ⟨i, hi⟩).symm
    have := errBlock_shift h0 p π π k (j - k) hk (by omega) hs
    rw [show k + (j - k) = j by omega] at this
    rw [this, CjL_apply, hB, Cj_embed_gen n (j - k) k (p + 2) B hk (by omega) (by omega),
      show k + (j - k) = j by omega]
