-- Prove2me | solution 1 for ChangingCache.UpperBound.lemma_4_3_R1_R2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:17:50.022082+00:00
-- url     : https://prove2.me/submissions/4967a13a-32b5-46e4-a802-67beaeb7449f

import Mathlib
import Definitions.hex_d1.hex_4f.Def_ChangingCache_UpperBound_NormalForm
import Theorems.hex_88.hex_1a.Thm_ChangingCache_UpperBound_lru_stack_property

open ChangingCache.UpperBound

namespace SimAux

variable {α : Type*}

/-- Split a `Forall₂` along a split of the left list at an element. -/
theorem forall₂_split {R : α → α → Prop} (XA : List α) (a : α) (YA LB : List α)
    (h : List.Forall₂ R (XA ++ a :: YA) LB) :
    ∃ XB b YB, LB = XB ++ b :: YB ∧ List.Forall₂ R XA XB ∧ R a b ∧ List.Forall₂ R YA YB := by
  induction XA generalizing LB with
  | nil =>
    cases h with
    | cons hab hrest => exact ⟨[], _, _, rfl, List.Forall₂.nil, hab, hrest⟩
  | cons x XA ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨XB, b, YB, rfl, h1, h2, h3⟩ := ih _ hrest
      exact ⟨_ :: XB, b, YB, rfl, List.Forall₂.cons hxy h1, h2, h3⟩

theorem forall₂_imp_mem {R R' : α → α → Prop} {XA XB : List α} (h : List.Forall₂ R XA XB)
    (himp : ∀ x ∈ XA, ∀ y ∈ XB, R x y → R' x y) : List.Forall₂ R' XA XB := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih =>
    refine List.Forall₂.cons (himp _ (by simp) _ (by simp) hxy) (ih ?_)
    intro x hx y hy hr
    exact himp x (by simp [hx]) y (by simp [hy]) hr

/-- Discarding: keeping a sub-collection of the left list, matched by position. -/
theorem forall₂_filter {R : α → α → Prop} (P : α → Bool) {LA LB : List α}
    (h : List.Forall₂ R LA LB) : ∃ LB', LB'.Sublist LB ∧ List.Forall₂ R (LA.filter P) LB' := by
  induction h with
  | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
  | @cons x y LA LB hxy _ ih =>
    obtain ⟨LB', hs, hf⟩ := ih
    by_cases hp : P x = true
    · refine ⟨y :: LB', hs.cons_cons y, ?_⟩
      rw [List.filter_cons_of_pos hp]
      exact List.Forall₂.cons hxy hf
    · refine ⟨LB', hs.cons y, ?_⟩
      rw [List.filter_cons_of_neg hp]
      exact hf

/-- Shifted pairing used when B skips a request. -/
theorem forall₂_shift (fA fB : α → ℕ) (b : α) {XA XB : List α}
    (h : List.Forall₂ (fun x y => fA x ≤ fB y) XA XB)
    (hc : List.Pairwise (fun u v => fB u < fB v) (XB ++ [b])) :
    ∃ c Z, XB ++ [b] = c :: Z ∧ List.Forall₂ (fun x y => fA x + 1 ≤ fB y) XA Z := by
  induction h with
  | nil => exact ⟨b, [], rfl, List.Forall₂.nil⟩
  | @cons x y XA' XB' hxy _ ih =>
    have hc' : List.Pairwise (fun u v => fB u < fB v) (XB' ++ [b]) :=
      (List.pairwise_cons.mp hc).2
    obtain ⟨c, Z, hZ, hf⟩ := ih hc'
    refine ⟨y, c :: Z, by rw [List.cons_append, hZ], List.Forall₂.cons ?_ hf⟩
    have hyc : fB y < fB c := by
      exact (List.pairwise_cons.mp hc).1 c (by show c ∈ XB' ++ [b]; rw [hZ]; simp)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hxy hyc)

variable [DecidableEq α]

theorem pairwise_idxOf (L : List α) (hL : L.Nodup) :
    L.Pairwise (fun u v => L.idxOf u < L.idxOf v) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [hL.idxOf_getElem i hi, hL.idxOf_getElem j hj]
  exact hij

/-- Index of `x` after erasing `p` from a duplicate-free list. -/
theorem idxOf_erase (L : List α) (hL : L.Nodup) (p x : α) (hx : x ∈ L) (hxp : x ≠ p) :
    (L.erase p).idxOf x = if p ∈ L ∧ L.idxOf p < L.idxOf x then L.idxOf x - 1 else L.idxOf x := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    have hnd := List.nodup_cons.mp hL
    by_cases hyp : y = p
    · subst hyp
      rw [List.erase_cons_head]
      have hxy : x ≠ y := hxp
      rw [List.idxOf_cons_ne L (Ne.symm hxy), List.idxOf_cons_self]
      simp
    · rw [List.erase_cons_tail (by simpa using hyp)]
      by_cases hxy : x = y
      · subst hxy
        simp only [List.idxOf_cons_self]
        simp
      · have hx' : x ∈ L := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h hxy
          · exact h
        rw [List.idxOf_cons_ne _ (Ne.symm hxy), List.idxOf_cons_ne _ (Ne.symm hxy),
          List.idxOf_cons_ne _ hyp, ih hnd.2 hx']
        have hpL : p ∈ y :: L ↔ p ∈ L := by
          simp [Ne.symm hyp]
        simp only [hpL, Nat.succ_eq_add_one]
        split_ifs with h1 h2 h2
        · omega
        · exact absurd ⟨h1.1, by omega⟩ h2
        · exact absurd ⟨h2.1, by omega⟩ h1
        · rfl

/-- Move-to-front changes indices. -/
theorem idxOf_mtf (L : List α) (hL : L.Nodup) (p x : α) (hx : x ∈ L) (hxp : x ≠ p) :
    (p :: L.erase p).idxOf x =
      if p ∈ L ∧ L.idxOf p < L.idxOf x then L.idxOf x else L.idxOf x + 1 := by
  rw [List.idxOf_cons_ne _ (Ne.symm hxp), idxOf_erase L hL p x hx hxp]
  split_ifs with h
  · have := h.2; omega
  · rfl

theorem filter_mem_sublist (L l : List α) (hL : L.Nodup) (hs : l.Sublist L) :
    L.filter (fun x => decide (x ∈ l)) = l := by
  induction hs with
  | slnil => rfl
  | @cons l₁ L₁ a hs ih =>
    have hnd := List.nodup_cons.mp hL
    have ha : a ∉ l₁ := fun h => hnd.1 (hs.subset h)
    rw [List.filter_cons_of_neg (by simpa using ha)]
    exact ih hnd.2
  | @cons_cons l₁ L₁ a hs ih =>
    have hnd := List.nodup_cons.mp hL
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    refine Eq.trans ?_ (ih hnd.2)
    apply List.filter_congr
    intro x hx
    have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
    simp only [List.mem_cons, hxa, false_or]

end SimAux



namespace SimAux

variable {α : Type*} [DecidableEq α]

theorem lruRun_append (C : ℕ → ℕ) (τ : List α) (q : α) :
    lruRun C (τ ++ [q]) = lruStep C (lruRun C τ) q := by
  unfold lruRun
  rw [List.foldl_append]
  rfl

theorem lruRun_succ (C : ℕ → ℕ) (σ : List α) (k : ℕ) (hk : k < σ.length) :
    lruRun C (σ.take (k + 1)) = lruStep C (lruRun C (σ.take k)) σ[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  exact lruRun_append C _ _

theorem stack_step (C : ℕ → ℕ) (st : LRUState α) (p : α) :
    (lruStep C st p).stack = p :: st.stack.erase p := by
  unfold lruStep; split_ifs <;> rfl

theorem misses_step (C : ℕ → ℕ) (st : LRUState α) (p : α) :
    (lruStep C st p).misses = st.misses + if p ∈ st.cache then 0 else 1 := by
  unfold lruStep; split_ifs <;> simp

theorem mem_cache_iff (C : ℕ → ℕ) (τ : List α) (x : α) :
    x ∈ (lruRun C τ).cache ↔
      x ∈ τ ∧ (lruRun C τ).stack.idxOf x < lruOccupancy C (lruRun C τ).misses := by
  obtain ⟨_, hc, hmem⟩ := lru_stack_property C τ
  rw [hc]
  constructor
  · intro h
    have hx : x ∈ (lruRun C τ).stack := List.mem_of_mem_take h
    exact ⟨(hmem x).mp hx, (List.mem_take_iff_idxOf_lt hx).mp h⟩
  · rintro ⟨h1, h2⟩
    exact (List.mem_take_iff_idxOf_lt ((hmem x).mpr h1)).mpr h2

theorem cache_sub (C : ℕ → ℕ) (τ : List α) (x : α) (h : x ∈ (lruRun C τ).cache) : x ∈ τ :=
  ((mem_cache_iff C τ x).mp h).1

theorem policyMisses_succ (σ : List α) (S : ℕ → Finset α) (k : ℕ) :
    policyMisses σ S (k + 1) = policyMisses σ S k + if missB σ S k then 1 else 0 := by
  cases h : missB σ S k <;> simp [policyMisses, List.range_succ, List.filter_append, h]

theorem missB_iff (σ : List α) (T : ℕ → Finset α) {i : ℕ} (hi : i < σ.length) :
    missB σ T i = true ↔ σ[i] ∉ T i := by
  unfold missB
  rw [List.getElem?_eq_getElem hi]
  simp

theorem policyMisses_congr (σ σ' : List α) (S S' : ℕ → Finset α) (r : ℕ)
    (h : ∀ u < r, missB σ' S' u = missB σ S u) : policyMisses σ' S' r = policyMisses σ S r := by
  unfold policyMisses
  congr 1
  apply List.filter_congr
  intro x hx
  exact h x (List.mem_range.mp hx)

theorem seen (m : ℕ → ℕ) (σ : List α) (T : ℕ → Finset α) (hT : IsLegal m σ T) :
    ∀ i ≤ σ.length, ∀ x ∈ T i, x ∈ σ.take i := by
  intro i
  induction i with
  | zero =>
    intro _ x hx
    rw [hT.1] at hx
    simp at hx
  | succ i ih =>
    intro hi x hx
    have hi' : i < σ.length := by omega
    have h1 := (hT.2 i hi').1 hx
    rw [Finset.mem_insert] at h1
    rw [List.take_add_one, List.getElem?_eq_getElem hi']
    simp only [List.mem_append, Option.toList_some, List.mem_singleton]
    rcases h1 with h | h
    · exact Or.inr h
    · exact Or.inl (ih (by omega) x h)

/-- The B-side well-formedness: legal, cold-only, every request an LRU miss. -/
def BOk (m C : ℕ → ℕ) (τ : List α) (Hs : ℕ → Finset α) : Prop :=
  IsLegal m τ Hs ∧ AllMissesCold τ Hs ∧ LRUAlwaysMisses C τ

theorem missB_ext_lt (τ : List α) (q : α) (Hs Hs' : ℕ → Finset α) (u : ℕ) (hu : u < τ.length)
    (h : Hs' u = Hs u) : missB (τ ++ [q]) Hs' u = missB τ Hs u := by
  unfold missB
  rw [List.getElem?_append_left hu, h]

theorem bok_extend (m C : ℕ → ℕ) (τ : List α) (Hs : ℕ → Finset α) (q : α) (H' : Finset α)
    (hB : BOk m C τ Hs) (hsub : H' ⊆ insert q (Hs τ.length))
    (hcap : q ∉ Hs τ.length →
      (Hs τ.length).card + 1 ≤ m (policyMisses τ Hs τ.length + 1) ∧ q ∉ τ)
    (hlru : q ∉ (lruRun C τ).cache) :
    BOk m C (τ ++ [q]) (Function.update Hs (τ.length + 1) H') ∧
      Function.update Hs (τ.length + 1) H' (τ ++ [q]).length = H' ∧
      policyMisses (τ ++ [q]) (Function.update Hs (τ.length + 1) H') (τ ++ [q]).length =
        policyMisses τ Hs τ.length + if q ∈ Hs τ.length then 0 else 1 := by
  obtain ⟨hL, hC, hR⟩ := hB
  set Hs' := Function.update Hs (τ.length + 1) H' with hHs'
  have hagree : ∀ u ≤ τ.length, Hs' u = Hs u := by
    intro u hu
    rw [hHs', Function.update_of_ne (by omega)]
  have hmiss : ∀ u < τ.length, missB (τ ++ [q]) Hs' u = missB τ Hs u :=
    fun u hu => missB_ext_lt τ q Hs Hs' u hu (hagree u hu.le)
  have hpm : ∀ u ≤ τ.length, policyMisses (τ ++ [q]) Hs' u = policyMisses τ Hs u :=
    fun u hu => policyMisses_congr _ _ _ _ u (fun w hw => hmiss w (by omega))
  have hlen : (τ ++ [q]).length = τ.length + 1 := by simp
  have hlast : (τ ++ [q])[τ.length]'(by simp) = q := by simp
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [hagree 0 (by omega)]; exact hL.1
  · intro u hu
    rw [hlen] at hu
    rcases Nat.lt_or_ge u τ.length with hu' | hu'
    · have hget : (τ ++ [q])[u] = τ[u] := List.getElem_append_left hu'
      rw [hget, hagree u hu'.le, hagree (u + 1) hu', hpm u hu'.le]
      exact hL.2 u hu'
    · have hu2 : u = τ.length := by omega
      subst hu2
      have hget : (τ ++ [q])[τ.length] = q := hlast
      rw [hget, hagree _ le_rfl, hpm _ le_rfl]
      refine ⟨?_, fun h => (hcap h).1⟩
      rw [hHs', Function.update_self]
      exact hsub
  · intro u hu hm
    rw [hlen] at hu
    rcases Nat.lt_or_ge u τ.length with hu' | hu'
    · rw [hmiss u hu'] at hm
      obtain ⟨_, hcold⟩ := hC u hu' hm
      refine ⟨by simp; omega, ?_⟩
      have hget : (τ ++ [q])[u] = τ[u] := List.getElem_append_left hu'
      rw [hget, List.take_append_of_le_length hu'.le]
      exact hcold
    · have hu2 : u = τ.length := by omega
      subst hu2
      rw [missB_iff _ _ (by simp), hlast, hagree _ le_rfl] at hm
      refine ⟨by simp, ?_⟩
      rw [hlast, List.take_left' rfl]
      exact (hcap hm).2
  · intro u hu
    rw [hlen] at hu
    rcases Nat.lt_or_ge u τ.length with hu' | hu'
    · have hget : (τ ++ [q])[u] = τ[u] := List.getElem_append_left hu'
      rw [hget, List.take_append_of_le_length hu'.le]
      exact hR u hu'
    · have hu2 : u = τ.length := by omega
      subst hu2
      rw [hlast, List.take_left' rfl]
      exact hlru
  · rw [hlen, hHs', Function.update_self]
  · rw [hlen, policyMisses_succ, hpm _ le_rfl]
    congr 1
    have hmb : missB (τ ++ [q]) Hs' τ.length = decide (q ∉ Hs τ.length) := by
      unfold missB
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, hagree _ le_rfl]
      simp
    rw [hmb]
    by_cases hq : q ∈ Hs τ.length <;> simp [hq]

theorem bok_shrink (m C : ℕ → ℕ) (τ : List α) (Hs : ℕ → Finset α) (H' : Finset α)
    (hB : BOk m C τ Hs) (hsub : H' ⊆ Hs τ.length) :
    BOk m C τ (Function.update Hs τ.length H') ∧
      Function.update Hs τ.length H' τ.length = H' ∧
      policyMisses τ (Function.update Hs τ.length H') τ.length = policyMisses τ Hs τ.length := by
  obtain ⟨hL, hC, hR⟩ := hB
  set Hs' := Function.update Hs τ.length H' with hHs'
  have hagree : ∀ u < τ.length, Hs' u = Hs u := by
    intro u hu
    rw [hHs', Function.update_of_ne (by omega)]
  have hmiss : ∀ u < τ.length, missB τ Hs' u = missB τ Hs u := by
    intro u hu
    unfold missB
    rw [hagree u hu]
  have hpm : ∀ u ≤ τ.length, policyMisses τ Hs' u = policyMisses τ Hs u :=
    fun u hu => policyMisses_congr _ _ _ _ u (fun w hw => hmiss w (by omega))
  have hsub' : ∀ u, Hs' u ⊆ Hs u := by
    intro u
    by_cases hu : u = τ.length
    · subst hu; rw [hHs', Function.update_self]; exact hsub
    · rw [hHs', Function.update_of_ne hu]
  refine ⟨⟨⟨?_, ?_⟩, ?_, hR⟩, ?_, hpm _ le_rfl⟩
  · exact Finset.subset_empty.mp (hL.1 ▸ hsub' 0)
  · intro u hu
    rw [hagree u hu, hpm u hu.le]
    exact ⟨(hsub' (u + 1)).trans (hL.2 u hu).1, (hL.2 u hu).2⟩
  · intro u hu hm
    rw [hmiss u hu] at hm
    exact hC u hu hm
  · rw [hHs', Function.update_self]

end SimAux



namespace SimAux

variable {α : Type*} [DecidableEq α]

theorem filter_length_card (L : List α) (hL : L.Nodup) (T : Finset α) (hT : ∀ x ∈ T, x ∈ L) :
    (L.filter (fun x => decide (x ∈ T))).length = T.card := by
  have h1 : (L.filter (fun x => decide (x ∈ T))).toFinset = T := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hT x h, h⟩⟩
  conv_rhs => rw [← h1]
  rw [List.toFinset_card_of_nodup (hL.filter _)]

theorem filter_mtf_fresh (L : List α) (hL : L.Nodup) (p : α) (T : Finset α) (hp : p ∉ T) :
    (p :: L.erase p).filter (fun x => decide (x ∈ insert p T)) =
      p :: L.filter (fun x => decide (x ∈ T)) := by
  rw [List.filter_cons_of_pos (by simp), hL.erase_eq_filter, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases hx : x = p
  · subst hx; simp [hp]
  · simp [hx]

theorem filter_mtf_held (L : List α) (p : α) (T : Finset α) (hp : p ∈ T) :
    (p :: L.erase p).filter (fun x => decide (x ∈ T)) =
      p :: (L.filter (fun x => decide (x ∈ T))).erase p := by
  rw [List.filter_cons_of_pos (by simp [hp]), List.erase_filter]

def Dom (C : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (i : ℕ) (τ : List α) (H : Finset α) :
    Prop :=
  List.Forall₂ (fun x y => (lruRun C (σ.take i)).stack.idxOf x ≤ (lruRun C τ).stack.idxOf y)
    ((lruRun C (σ.take i)).stack.filter (fun x => decide (x ∈ S i)))
    ((lruRun C τ).stack.filter (fun x => decide (x ∈ H)))

def Inv (m C : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (i : ℕ) (τ : List α)
    (Hs : ℕ → Finset α) : Prop :=
  BOk m C τ Hs ∧ policyMisses τ Hs τ.length = policyMisses σ S i ∧
    (lruRun C (σ.take i)).misses ≤ (lruRun C τ).misses ∧ Dom C σ S i τ (Hs τ.length)

theorem finish (m C : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (i : ℕ) (τ' : List α)
    (Hs' : ℕ → Finset α) (PA : Finset α) (hB : BOk m C τ' Hs')
    (hj : policyMisses τ' Hs' τ'.length = policyMisses σ S (i + 1))
    (hk : (lruRun C (σ.take (i + 1))).misses ≤ (lruRun C τ').misses)
    (hPA : S (i + 1) ⊆ PA)
    (hD : List.Forall₂
      (fun x y => (lruRun C (σ.take (i + 1))).stack.idxOf x ≤ (lruRun C τ').stack.idxOf y)
      ((lruRun C (σ.take (i + 1))).stack.filter (fun x => decide (x ∈ PA)))
      ((lruRun C τ').stack.filter (fun x => decide (x ∈ Hs' τ'.length)))) :
    ∃ τ'' Hs'', Inv m C σ S (i + 1) τ'' Hs'' := by
  obtain ⟨LB', hsubl, hF⟩ := forall₂_filter (fun x => decide (x ∈ S (i + 1))) hD
  have hH' : LB'.toFinset ⊆ Hs' τ'.length := by
    intro y hy
    rw [List.mem_toFinset] at hy
    have := (List.mem_filter.mp (hsubl.subset hy)).2
    simpa using this
  obtain ⟨hB2, hcur, hpm⟩ := bok_shrink m C τ' Hs' LB'.toFinset hB hH'
  refine ⟨τ', Function.update Hs' τ'.length LB'.toFinset, hB2, by rw [hpm, hj], hk, ?_⟩
  unfold Dom
  rw [hcur]
  have hA : (lruRun C (σ.take (i + 1))).stack.filter (fun x => decide (x ∈ S (i + 1))) =
      ((lruRun C (σ.take (i + 1))).stack.filter (fun x => decide (x ∈ PA))).filter
        (fun x => decide (x ∈ S (i + 1))) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x ∈ S (i + 1)
    · simp [hx, hPA hx]
    · simp [hx]
  have hBl : (lruRun C τ').stack.filter (fun x => decide (x ∈ LB'.toFinset)) = LB' := by
    have hnd := (lru_stack_property C τ').1
    have := filter_mem_sublist _ LB' hnd (hsubl.trans List.filter_sublist)
    rw [← this]
    apply List.filter_congr
    intro x _
    simp [this]
  rw [hA, hBl]
  exact hF

theorem inv_zero (m C : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (hS : IsLegal m σ S) :
    Inv m C σ S 0 [] (fun _ => ∅) := by
  refine ⟨⟨⟨rfl, fun u hu => by simp at hu⟩, fun u hu => by simp at hu,
    fun u hu => by simp at hu⟩, ?_, ?_, ?_⟩
  · simp [policyMisses]
  · simp [lruRun]
  · unfold Dom
    simp [lruRun]

theorem step (m C : ℕ → ℕ) [Infinite α] (σ : List α) (S : ℕ → Finset α) (hS : IsLegal m σ S)
    (i : ℕ) (hi : i < σ.length) (τ : List α) (Hs : ℕ → Finset α)
    (hI : Inv m C σ S i τ Hs) : ∃ τ' Hs', Inv m C σ S (i + 1) τ' Hs' := by
  obtain ⟨hB, hj, hk, hD⟩ := hI
  unfold Dom at hD
  set L := (lruRun C (σ.take i)).stack with hLdef
  set M := (lruRun C τ).stack with hMdef
  set p := σ[i] with hpdef
  set H := Hs τ.length with hHdef
  have hAstep : lruRun C (σ.take (i + 1)) = lruStep C (lruRun C (σ.take i)) p :=
    lruRun_succ C σ i hi
  have hLnd : L.Nodup := (lru_stack_property C (σ.take i)).1
  have hMnd : M.Nodup := (lru_stack_property C τ).1
  have hSiL : ∀ x ∈ S i, x ∈ L := by
    intro x hx
    exact ((lru_stack_property C (σ.take i)).2.2 x).mpr (seen m σ S hS i hi.le x hx)
  have hHτ : ∀ y ∈ H, y ∈ τ := by
    intro y hy
    have := seen m τ Hs hB.1 τ.length le_rfl y hy
    rwa [List.take_length] at this
  have hHM : ∀ y ∈ H, y ∈ M := fun y hy => ((lru_stack_property C τ).2.2 y).mpr (hHτ y hy)
  have hstA := hS.2 i hi
  have hjA : policyMisses σ S (i + 1) = policyMisses σ S i + if p ∈ S i then 0 else 1 := by
    rw [policyMisses_succ]
    congr 1
    by_cases hp : p ∈ S i
    · have : missB σ S i = false := by
        cases h : missB σ S i
        · rfl
        · exact absurd hp ((missB_iff σ S hi).mp h)
      simp [this, hp]
    · have : missB σ S i = true := (missB_iff σ S hi).mpr hp
      simp [this, hp]
  have hkA : (lruRun C (σ.take (i + 1))).misses ≤ (lruRun C (σ.take i)).misses + 1 := by
    rw [hAstep, misses_step]; split_ifs <;> omega
  have hstackA : (lruRun C (σ.take (i + 1))).stack = p :: L.erase p := by
    rw [hAstep, stack_step]
  by_cases hp : p ∈ S i
  · -- OPT hit in A
    have hpLA : p ∈ L.filter (fun x => decide (x ∈ S i)) := by
      simp [hp, hSiL p hp]
    obtain ⟨XA, YA, hsplit⟩ := List.append_of_mem hpLA
    rw [hsplit] at hD
    obtain ⟨XB, y, YB, hLB, hX, hpy, hY⟩ := forall₂_split XA p YA _ hD
    have hPA : (XA ++ p :: YA).Pairwise (fun u v => L.idxOf u < L.idxOf v) := by
      rw [← hsplit]; exact (pairwise_idxOf L hLnd).sublist List.filter_sublist
    have hPB : (XB ++ y :: YB).Pairwise (fun u v => M.idxOf u < M.idxOf v) := by
      rw [← hLB]; exact (pairwise_idxOf M hMnd).sublist List.filter_sublist
    rw [List.pairwise_append, List.pairwise_cons] at hPA hPB
    have hXAlt : ∀ x ∈ XA, L.idxOf x < L.idxOf p := fun x hx => hPA.2.2 x hx p (by simp)
    have hYAgt : ∀ x ∈ YA, L.idxOf p < L.idxOf x := hPA.2.1.1
    have hXBlt : ∀ x ∈ XB, M.idxOf x < M.idxOf y := fun x hx => hPB.2.2 x hx y (by simp)
    have hYBgt : ∀ x ∈ YB, M.idxOf y < M.idxOf x := hPB.2.1.1
    have hmemA : ∀ x ∈ XA ++ p :: YA, x ∈ L ∧ x ∈ S i := by
      intro x hx; rw [← hsplit] at hx; simpa using hx
    have hmemB : ∀ x ∈ XB ++ y :: YB, x ∈ M ∧ x ∈ H := by
      intro x hx; rw [← hLB] at hx; simpa using hx
    have hLAnd : (XA ++ p :: YA).Nodup := by rw [← hsplit]; exact hLnd.filter _
    have hLBnd : (XB ++ y :: YB).Nodup := by rw [← hLB]; exact hMnd.filter _
    have hpXA : p ∉ XA := fun h => (List.nodup_middle.mp hLAnd |> List.nodup_cons.mp).1
      (List.mem_append_left _ h)
    have hyXB : y ∉ XB := fun h => (List.nodup_middle.mp hLBnd |> List.nodup_cons.mp).1
      (List.mem_append_left _ h)
    have hxne : ∀ x ∈ XA ++ YA, x ≠ p := by
      intro x hx hxp; subst hxp
      exact (List.nodup_middle.mp hLAnd |> List.nodup_cons.mp).1 hx
    have hyne : ∀ x ∈ XB ++ YB, x ≠ y := by
      intro x hx hxp; subst hxp
      exact (List.nodup_middle.mp hLBnd |> List.nodup_cons.mp).1 hx
    have hpL : p ∈ L := hSiL p hp
    have hyH : y ∈ H := (hmemB y (by simp)).2
    have hyM : y ∈ M := (hmemB y (by simp)).1
    -- new A list
    have hLApre : (lruRun C (σ.take (i + 1))).stack.filter (fun x => decide (x ∈ S i)) =
        p :: (XA ++ YA) := by
      rw [hstackA, filter_mtf_held L p (S i) hp, hsplit, List.erase_append_right _ hpXA,
        List.erase_cons_head]
    have hgA : ∀ x ∈ XA ++ YA, (p :: L.erase p).idxOf x =
        if L.idxOf p < L.idxOf x then L.idxOf x else L.idxOf x + 1 := by
      intro x hx
      have hxL : x ∈ L := (hmemA x (by simp at hx ⊢; tauto)).1
      rw [idxOf_mtf L hLnd p x hxL (hxne x hx)]
      simp [hpL]
    have hjA' : policyMisses σ S (i + 1) = policyMisses σ S i := by rw [hjA]; simp [hp]
    by_cases hyc : y ∈ (lruRun C τ).cache
    · -- B skips this request
      refine finish m C σ S i τ Hs (S i) hB (by rw [hj, hjA']) ?_ (by
        have := hstA.1; intro x hx; have := this hx; rw [Finset.mem_insert] at this
        rcases this with h | h
        · rw [h]; exact hp
        · exact h) ?_
      · rw [hAstep, misses_step]
        by_cases hkk : (lruRun C (σ.take i)).misses < (lruRun C τ).misses
        · split_ifs <;> omega
        · have heq : (lruRun C (σ.take i)).misses = (lruRun C τ).misses := by omega
          have hpc : p ∈ (lruRun C (σ.take i)).cache := by
            rw [mem_cache_iff]
            refine ⟨((lru_stack_property C (σ.take i)).2.2 p).mp hpL, ?_⟩
            have h2 := ((mem_cache_iff C τ y).mp hyc).2
            rw [heq]
            exact lt_of_le_of_lt hpy h2
          rw [if_pos hpc]; omega
      · rw [hLApre, hstackA]
        have hPXBy : (XB ++ [y]).Pairwise (fun u v => M.idxOf u < M.idxOf v) := by
          rw [List.pairwise_append]
          refine ⟨hPB.1, by simp, ?_⟩
          intro a ha b hb
          simp at hb; subst hb; exact hXBlt a ha
        obtain ⟨c, Z, hcZ, hXZ⟩ := forall₂_shift (L.idxOf) (M.idxOf) y hX hPXBy
        have hLB' : (lruRun C τ).stack.filter (fun x => decide (x ∈ Hs τ.length)) =
            c :: (Z ++ YB) := by
          rw [← hMdef, ← hHdef, hLB, show XB ++ y :: YB = (XB ++ [y]) ++ YB by simp, hcZ]
          rfl
        rw [hLB']
        refine List.Forall₂.cons (by simp) (List.rel_append ?_ ?_)
        · refine forall₂_imp_mem hXZ ?_
          intro x hx z _ hxz
          rw [hgA x (by simp [hx]), if_neg (by have := hXAlt x hx; omega)]
          exact hxz
        · refine forall₂_imp_mem hY ?_
          intro x hx z _ hxz
          rw [hgA x (by simp [hx]), if_pos (hYAgt x hx)]
          exact hxz
    · -- B requests its partner page y
      obtain ⟨hB2, hcur, hpm⟩ := bok_extend m C τ Hs y H hB (Finset.subset_insert _ _)
        (fun h => absurd hyH h) hyc
      refine finish m C σ S i (τ ++ [y]) _ (S i) hB2 (by rw [hpm, hj, hjA', if_pos (show y ∈ Hs τ.length from hyH)]; simp) ?_
        (by
          have := hstA.1; intro x hx; have := this hx; rw [Finset.mem_insert] at this
          rcases this with h | h
          · rw [h]; exact hp
          · exact h) ?_
      · rw [lruRun_append, misses_step, if_neg hyc]; omega
      · rw [hcur, hLApre, hstackA, lruRun_append, stack_step, ← hMdef, filter_mtf_held M y H hyH, hLB,
          List.erase_append_right _ hyXB, List.erase_cons_head]
        have hgB : ∀ x ∈ XB ++ YB, (y :: M.erase y).idxOf x =
            if M.idxOf y < M.idxOf x then M.idxOf x else M.idxOf x + 1 := by
          intro x hx
          have hxM : x ∈ M := (hmemB x (by simp at hx ⊢; tauto)).1
          rw [idxOf_mtf M hMnd y x hxM (hyne x hx)]
          simp [hyM]
        refine List.Forall₂.cons (by simp) (List.rel_append ?_ ?_)
        · refine forall₂_imp_mem hX ?_
          intro x hx z hz hxz
          rw [hgA x (by simp [hx]), if_neg (by have := hXAlt x hx; omega),
            hgB z (by simp [hz]), if_neg (by have := hXBlt z hz; omega)]
          show _ ≤ _
          omega
        · refine forall₂_imp_mem hY ?_
          intro x hx z hz hxz
          rw [hgA x (by simp [hx]), if_pos (hYAgt x hx), hgB z (by simp [hz]),
            if_pos (hYBgt z hz)]
          exact hxz
  · -- OPT miss in A: B requests a fresh page
    obtain ⟨f, hf⟩ := Infinite.exists_notMem_finset τ.toFinset
    have hfτ : f ∉ τ := by simpa using hf
    have hfH : f ∉ H := fun h => hfτ (hHτ f h)
    have hfM : f ∉ M := fun h => hfτ (((lru_stack_property C τ).2.2 f).mp h)
    have hfc : f ∉ (lruRun C τ).cache := fun h => hfτ (cache_sub C τ f h)
    have hcard : H.card = (S i).card := by
      rw [← filter_length_card M hMnd H hHM, ← filter_length_card L hLnd (S i) hSiL]
      exact hD.length_eq.symm
    obtain ⟨hB2, hcur, hpm⟩ := bok_extend m C τ Hs f (insert f H) hB subset_rfl
      (fun _ => ⟨by rw [hcard, hj]; exact hstA.2 hp, hfτ⟩) hfc
    refine finish m C σ S i (τ ++ [f]) _ (insert p (S i)) hB2
      (by rw [hpm, hj, hjA, if_neg (show f ∉ Hs τ.length from hfH)]; simp [hp]) ?_ hstA.1 ?_
    · rw [lruRun_append, misses_step, if_neg hfc]; omega
    · rw [hcur, hstackA, filter_mtf_fresh L hLnd p (S i) hp, lruRun_append, stack_step, ← hMdef,
        filter_mtf_fresh M hMnd f H hfH, List.erase_of_not_mem hfM]
      refine List.Forall₂.cons (by simp) ?_
      refine forall₂_imp_mem hD ?_
      intro x hx z hz hxz
      have hxL : x ∈ L := (List.mem_filter.mp hx).1
      have hxS : x ∈ S i := by simpa using (List.mem_filter.mp hx).2
      have hxp : x ≠ p := fun h => hp (h ▸ hxS)
      have hzM : z ∈ M := (List.mem_filter.mp hz).1
      have hzf : z ≠ f := fun h => hfM (h ▸ hzM)
      rw [idxOf_mtf L hLnd p x hxL hxp, List.idxOf_cons_ne _ (Ne.symm hzf)]
      show _ ≤ _
      split_ifs <;> omega

theorem inv_all (m C : ℕ → ℕ) [Infinite α] (σ : List α) (S : ℕ → Finset α)
    (hS : IsLegal m σ S) : ∀ i ≤ σ.length, ∃ τ Hs, Inv m C σ S i τ Hs := by
  intro i
  induction i with
  | zero => intro _; exact ⟨[], _, inv_zero m C σ S hS⟩
  | succ i ih =>
    intro hi
    obtain ⟨τ, Hs, h⟩ := ih (by omega)
    exact step m C σ S hS i (by omega) τ Hs h

theorem lru_misses (C : ℕ → ℕ) (σ : List α) (h1 : LRUAlwaysMisses C σ) :
    ∀ k ≤ σ.length, (lruRun C (σ.take k)).misses = k := by
  intro k
  induction k with
  | zero => intro _; simp [lruRun]
  | succ k ih =>
    intro hk
    have hk' : k < σ.length := by omega
    rw [lruRun_succ C σ k hk', misses_step, if_neg (h1 k hk'), ih (by omega)]

end SimAux

open SimAux in
theorem solution {α : Type*} [DecidableEq α] [Infinite α] (C m : ℕ → ℕ) (σ : List α)
    (S : ℕ → Finset α) (hS : IsLegal m σ S) :
    ∃ (σ' : List α) (S' : ℕ → Finset α),
      IsLegal m σ' S' ∧ AllMissesCold σ' S' ∧ LRUAlwaysMisses C σ' ∧
      policyMisses σ' S' σ'.length = policyMisses σ S σ.length ∧
      (lruRun C σ).misses ≤ σ'.length := by
  obtain ⟨τ, Hs, hB, hj, hk, _⟩ := inv_all m C σ S hS σ.length le_rfl
  refine ⟨τ, Hs, hB.1, hB.2.1, hB.2.2, hj, ?_⟩
  rw [List.take_length] at hk
  have := lru_misses C τ hB.2.2 τ.length le_rfl
  rw [List.take_length] at this
  omega
