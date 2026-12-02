-- Prove2me | solution 1 for AuctionMatroidInt.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:46:49.32232+00:00
-- url     : https://prove2.me/submissions/6bfe8267-b29b-43df-95cd-cf39d5671198

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase
import Definitions.hex_29.hex_a8.Def_AuctionMatroidInt_maxBaseWeight
import Definitions.hex_62.hex_98.Def_AuctionMatroidInt_roundUp
import Definitions.hex_55.hex_a7.Def_CombOpt_MatroidPolytope_weight
import Definitions.hex_ae.hex_23.Def_AuctionMatroidInt_Loopless
import Definitions.hex_6b.hex_0e.Def_AuctionMatroidInt_Alg3RoundStart
import Definitions.hex_1f.hex_6b.Def_AuctionMatroidInt_potential
import Definitions.hex_43.hex_7b.Def_CombOpt_MatroidPolytope_IsMaxWeightIndep
import Theorems.hex_39.hex_86.Thm_AuctionMatroidInt_lemma_5_3
import Theorems.hex_90.hex_39.Thm_AuctionMatroidInt_lemma_5_4

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Basic

open CombOpt.MatroidPolytope

variable {α : Type*} [DecidableEq α]

end AuctionMatroidInt.Dev.Basic
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Conv

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.Conv
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L51

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma lambda_nonneg (ε : ℝ) (hε : 0 < ε) (x : ℝ) (h : InLambda ε x) : 0 ≤ x := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact le_rfl
  · exact (zpow_pos (by linarith) k).le

lemma lambda_two (ε : ℝ) (hε : 0 < ε) (a b : ℝ) (ha : InLambda ε a) (hb : InLambda ε b)
    (hab : a < b) : a ≤ b / (1 + ε) := by
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  have hpos : (0 : ℝ) < 1 + ε := by linarith
  rcases hb with rfl | ⟨m, rfl⟩
  · have := lambda_nonneg ε hε a ha; linarith
  · rcases ha with rfl | ⟨k, rfl⟩
    · exact div_nonneg (zpow_pos hpos m).le hpos.le
    · have hkm : k < m := (zpow_lt_zpow_iff_right₀ h1).mp hab
      have : (1 + ε) ^ k ≤ (1 + ε) ^ (m - 1) := zpow_le_zpow_right₀ h1.le (by omega)
      calc (1 + ε) ^ k ≤ (1 + ε) ^ (m - 1) := this
        _ = (1 + ε) ^ m / (1 + ε) := by
          rw [zpow_sub₀ hpos.ne', zpow_one]

end AuctionMatroidInt.Dev.L51

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Alg3

open CombOpt.MatroidPolytope AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The price/set invariant of Observation 5.2 (a). -/
def Inv (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) : Prop :=
  I₂ X ∧ ∀ e ∈ X, ε * w e ≤ π e ∧ π e < w e

lemma roundUp_pos_iff (ε u : ℝ) (hε : 0 < ε) : 0 < roundUp ε u ↔ 0 < u := by
  unfold roundUp
  split_ifs with h
  · simp only [h, iff_true]; exact zpow_pos (by linarith) _
  · simp [h]

lemma pbar_swap (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : ¬ I₂ (insert e X)) (f : α) (hf : f ∈ fundCircuitErase I₂ X e)
    (hmin : ∀ g ∈ fundCircuitErase I₂ X e, π f ≤ π g) : pbar I₂ X π e = π f := by
  unfold pbar
  have hne : (fundCircuitErase I₂ X e).Nonempty := ⟨f, hf⟩
  rw [if_neg he, if_neg hI, dif_pos hne]
  exact le_antisymm (Finset.inf'_le _ hf) (Finset.le_inf' _ _ hmin)

lemma pbar_ins (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : I₂ (insert e X)) : pbar I₂ X π e = 0 := by
  unfold pbar
  rw [if_neg he, if_pos hI]

lemma price_notin (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) : price ε w I₂ X π e = pbar I₂ X π e + ε * w e := by
  unfold price; rw [if_neg he]

open Classical in
/-- All facts about an executed step (Lines 7-14). -/
lemma exec_facts (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₂ : Finset α → Prop)
    (e : α) (s s' : Alg3State α) (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X)
    (hex : Alg3Exec ε w I₂ e s s') :
    I₂ s'.X ∧ e ∈ s'.X ∧ s'.π e = price ε w I₂ s.X s.π e ∧ (∀ x, x ≠ e → s'.π x = s.π x) ∧
      s'.X ⊆ insert e s.X ∧ ε * w e ≤ price ε w I₂ s.X s.π e ∧
      weight s'.π s'.X = weight s.π s.X + ε * w e := by
  obtain ⟨hY, hπ, hrest⟩ := hex
  have hπe : s'.π e = price ε w I₂ s.X s.π e := by rw [hπ]; simp
  have hπx : ∀ x, x ≠ e → s'.π x = s.π x := by intro x hx; rw [hπ]; simp [hx]
  by_cases hI : I₂ (insert e s.X)
  · rw [if_pos hI] at hrest
    have hp : price ε w I₂ s.X s.π e = ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_ins ε w I₂ _ _ _ he hI]; ring
    refine ⟨hrest ▸ hI, hrest ▸ Finset.mem_insert_self _ _, hπe, hπx, hrest ▸ le_rfl,
      hp ▸ le_rfl, ?_⟩
    rw [hrest]
    unfold weight
    rw [Finset.sum_insert he, hπe, hp]
    rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ hx)))]
    ring
  · rw [if_neg hI] at hrest
    obtain ⟨f, hf, hmin, hX'⟩ := hrest
    have hfX : f ∈ s.X := (Finset.mem_filter.mp hf).1
    have hfe : f ≠ e := fun h => he (h ▸ hfX)
    have hp : price ε w I₂ s.X s.π e = s.π f + ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_swap ε w I₂ _ _ _ he hI f hf hmin]
    have hfI : I₂ ((insert e s.X).erase f) := (Finset.mem_filter.mp hf).2
    have hpf := (hX.2 f hfX).1
    have hwf := hw f
    refine ⟨hX' ▸ hfI, hX' ▸ Finset.mem_erase.mpr ⟨hfe.symm, Finset.mem_insert_self _ _⟩, hπe, hπx,
      hX' ▸ Finset.erase_subset _ _, ?_, ?_⟩
    · rw [hp]; nlinarith
    · rw [hX', Finset.erase_insert_of_ne hfe.symm]
      unfold weight
      have hne : e ∉ s.X.erase f := fun h => he (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hne, hπe, hp]
      rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ Finset.mem_of_mem_erase hx)))]
      rw [Finset.sum_erase_eq_sub hfX]
      ring

open Classical in
lemma step_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (e : α) (s s' : Alg3State α)
    (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X) (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s') :
    Inv ε w I₂ s'.X s'.π ∧ s'.X ⊆ insert e s.X := by
  rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hX he hex
    have hq : 0 < roundUp ε (w e - price ε w I₂ s.X s.π e) := by
      have := hc.2.1
      rw [← hc.1] at this
      exact this
    have hlt := (roundUp_pos_iff ε _ hε).mp hq
    refine ⟨⟨h1, fun x hx => ?_⟩, h5⟩
    by_cases hxe : x = e
    · subst hxe
      rw [h3]; exact ⟨h6, by linarith⟩
    · have := h5 hx
      have hxs : x ∈ s.X := by
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h hxe
        · exact h
      rw [h4 x hxe]; exact hX.2 x hxs
  · exact ⟨hX, Finset.subset_insert _ _⟩

lemma scan_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (l : List α) (s s'' : Alg3State α)
    (hscan : Alg3Scan ε w I₁ I₂ Xs πs l s s'') :
    l.Nodup → (∀ e ∈ l, e ∉ s.X) → Inv ε w I₂ s.X s.π →
      Inv ε w I₂ s''.X s''.π ∧ s''.X ⊆ s.X ∪ l.toFinset := by
  induction hscan with
  | nil s => intro _ _ h; exact ⟨h, Finset.subset_union_left⟩
  | cons e l s s' s'' hstep hrest ih =>
    intro hnd hnot hinv
    have hnd' := List.nodup_cons.mp hnd
    have he : e ∉ s.X := hnot e (List.mem_cons_self)
    obtain ⟨hinv', hsub⟩ := step_inv ε hε w hw I₁ I₂ Xs πs e s s' hinv he hstep
    have hnot' : ∀ x ∈ l, x ∉ s'.X := by
      intro x hx hxX
      rcases Finset.mem_insert.mp (hsub hxX) with h | h
      · exact hnd'.1 (h ▸ hx)
      · exact hnot x (List.mem_cons_of_mem _ hx) h
    obtain ⟨h1, h2⟩ := ih hnd'.2 hnot' hinv'
    refine ⟨h1, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (h2 hx) with h | h
    · rcases Finset.mem_insert.mp (hsub h) with rfl | h'
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (by simp at h ⊢; exact Or.inr h)

lemma roundStart_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (X : Finset α) (π : α → ℝ)
    (h : Alg3RoundStart ε w I₁ I₂ X π) : Inv ε w I₂ X π := by
  induction h with
  | init π₀ => exact ⟨hI₂.1.1, by simp⟩
  | next X π s' _ hround ih =>
    obtain ⟨l, hnd, hmem, hscan⟩ := hround
    exact (scan_inv ε hε w hw I₁ I₂ X π l _ _ hscan hnd
      (fun e he => (hmem e).mp he) ih).1

lemma partial_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (Xs : Finset α) (πs : α → ℝ)
    (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs) (l : List α) (s : Alg3State α)
    (hs : Alg3Partial ε w I₁ I₂ Xs πs l s) :
    Inv ε w I₂ s.X s.π ∧ s.X ⊆ Xs ∪ l.toFinset := by
  obtain ⟨hnd, hnot, hscan⟩ := hs
  exact scan_inv ε hε w hw I₁ I₂ Xs πs l _ _ hscan hnd hnot
    (roundStart_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart)

end AuctionMatroidInt.Dev.Alg3

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L55

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.L51

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.L55

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L55
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Span

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.L55

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.Span

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.Span

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L54

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma scan_append (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (l1 l2 : List α) (a b c : Alg3State α) (h1 : Alg3Scan ε w I₁ I₂ Xs πs l1 a b)
    (h2 : Alg3Scan ε w I₁ I₂ Xs πs l2 b c) : Alg3Scan ε w I₁ I₂ Xs πs (l1 ++ l2) a c := by
  induction h1 with
  | nil s => simpa using h2
  | cons e l s s' s'' hstep hrest ih =>
    exact Alg3Scan.cons e _ s s' c hstep (ih h2)

/-- The invariants (1), (2) of the proof of Lemma 5.4. -/
def Q (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (s : Alg3State α) : Prop :=
  Xs ⊆ s.Y ∧ s.X ⊆ s.Y ∧ (∃ B, IsMaxBase I₁ (utility ε w I₂ Xs πs) B ∧ s.Y ⊆ B) ∧
    ∀ e' ∈ s.X, utility ε w I₂ s.X s.π e' = utility ε w I₂ Xs πs e'

open Classical in
lemma step_Q (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (e : α) (s s' : Alg3State α)
    (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X) (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s')
    (hQ : Q ε w I₁ I₂ Xs πs s) : Q ε w I₁ I₂ Xs πs s' := by
  rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hX he hex
    obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := hQ
    have hY : s'.Y = insert e s.Y := hex.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hY]; exact hQ1.trans (Finset.subset_insert _ _)
    · rw [hY]
      intro x hx
      rcases Finset.mem_insert.mp (h5 hx) with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hQ2 h)
    · obtain ⟨B, hB, hsub⟩ := hc.2.2
      exact ⟨B, hB, hY ▸ hsub⟩
    · intro e' he'
      by_cases hee : e' = e
      · subst hee
        unfold utility
        have : price ε w I₂ s'.X s'.π e' = price ε w I₂ s.X s.π e' := by
          unfold price at h3 ⊢
          rw [if_pos h2, h3]
        rw [this]
        exact hc.1
      · have hxs : e' ∈ s.X := by
          rcases Finset.mem_insert.mp (h5 he') with h | h
          · exact absurd h hee
          · exact h
        have : price ε w I₂ s'.X s'.π e' = price ε w I₂ s.X s.π e' := by
          unfold price
          rw [if_pos he', if_pos hxs, h4 e' hee]
        rw [← hQ4 e' hxs]
        unfold utility
        rw [this]
  · exact hQ

lemma scan_Q (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁) (hL₂ : Loopless I₂)
    (Xs : Finset α) (πs : α → ℝ) (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (l : List α) (s s'' : Alg3State α)
    (hscan : Alg3Scan ε w I₁ I₂ Xs πs l s s'') :
    ∀ pre : List α, Alg3Partial ε w I₁ I₂ Xs πs pre s → (pre ++ l).Nodup →
      (∀ e ∈ l, e ∉ Xs) → Q ε w I₁ I₂ Xs πs s →
      Q ε w I₁ I₂ Xs πs s'' ∧
        ∀ e', utility ε w I₂ s''.X s''.π e' ≤ utility ε w I₂ s.X s.π e' := by
  induction hscan with
  | nil s => intro pre _ _ _ hQ; exact ⟨hQ, fun e' => le_rfl⟩
  | cons e l s s' s'' hstep hrest ih =>
    intro pre hpart hnd hnot hQ
    obtain ⟨hinv, hsub⟩ := partial_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart pre s hpart
    have hnd' : (pre ++ e :: l).Nodup := hnd
    have hel : e ∉ pre := by
      intro h
      have := List.nodup_append.mp hnd'
      exact this.2.2 e h e (List.mem_cons_self) rfl
    have heXs : e ∉ Xs := hnot e (List.mem_cons_self)
    have heX : e ∉ s.X := by
      intro h
      rcases Finset.mem_union.mp (hsub h) with h' | h'
      · exact heXs h'
      · exact hel (List.mem_toFinset.mp h')
    have hQ' := step_Q ε hε w hw I₁ I₂ Xs πs e s s' hinv heX hstep hQ
    have hmono := fun e' => AuctionMatroidInt.lemma_5_3 ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs
      hstart pre s hpart e heXs hel s' hstep e'
    have hpart' : Alg3Partial ε w I₁ I₂ Xs πs (pre ++ [e]) s' := by
      obtain ⟨hn, hm, hsc⟩ := hpart
      refine ⟨?_, ?_, ?_⟩
      · have := List.nodup_append.mp (show ((pre ++ [e]) ++ l).Nodup by simpa using hnd')
        exact this.1
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hm x h
        · rw [List.mem_singleton] at h; exact h ▸ heXs
      · exact scan_append ε w I₁ I₂ Xs πs pre [e] _ s s' hsc (Alg3Scan.cons e [] s s' s' hstep (Alg3Scan.nil s'))
    have := ih (pre ++ [e]) hpart' (by simpa using hnd') (fun x hx => hnot x (List.mem_cons_of_mem _ hx)) hQ'
    exact ⟨this.1, fun e' => (this.2 e').trans (hmono e').2.2⟩

end AuctionMatroidInt.Dev.L54

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L54

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L56

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51 AuctionMatroidInt.Dev.L54

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma inLambda_roundUp (ε u : ℝ) : InLambda ε (roundUp ε u) := by
  unfold roundUp InLambda
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

lemma scan_decomp (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (l : List α) (s s'' : Alg3State α) (h : Alg3Scan ε w I₁ I₂ Xs πs l s s'') (e : α) (he : e ∈ l) :
    ∃ l1 l2 s1 s2, l = l1 ++ e :: l2 ∧ Alg3Scan ε w I₁ I₂ Xs πs l1 s s1 ∧
      Alg3Step ε w I₁ I₂ Xs πs e s1 s2 ∧ Alg3Scan ε w I₁ I₂ Xs πs l2 s2 s'' := by
  induction h with
  | nil s => simp at he
  | cons e0 l s s' s'' hstep hrest ih =>
    by_cases hee : e = e0
    · subst hee
      exact ⟨[], l, s, s', rfl, Alg3Scan.nil s, hstep, hrest⟩
    · have : e ∈ l := by
        rcases List.mem_cons.mp he with h | h
        · exact absurd h hee
        · exact h
      obtain ⟨l1, l2, s1, s2, hl, h1, h2, h3⟩ := ih this
      exact ⟨e0 :: l1, l2, s1, s2, by simp [hl], Alg3Scan.cons e0 l1 s s' s1 hstep h1, h2, h3⟩

lemma scan_Y_mono (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (l : List α) (s s'' : Alg3State α) (h : Alg3Scan ε w I₁ I₂ Xs πs l s s'') : s.Y ⊆ s''.Y := by
  induction h with
  | nil s => exact Finset.Subset.refl _
  | cons e l s s' s'' hstep hrest ih =>
    refine Finset.Subset.trans ?_ ih
    rcases hstep with ⟨_, hex⟩ | ⟨_, rfl⟩
    · rw [hex.1]; exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

lemma partial_snoc (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (pre : List α) (e : α) (s s' : Alg3State α) (hp : Alg3Partial ε w I₁ I₂ Xs πs pre s)
    (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s') (hnd : (pre ++ [e]).Nodup) (heXs : e ∉ Xs) :
    Alg3Partial ε w I₁ I₂ Xs πs (pre ++ [e]) s' := by
  obtain ⟨hn, hm, hsc⟩ := hp
  refine ⟨hnd, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hm x h
    · rw [List.mem_singleton] at h; exact h ▸ heXs
  · exact scan_append ε w I₁ I₂ Xs πs pre [e] _ s s' hsc
      (Alg3Scan.cons e [] s s' s' hstep (Alg3Scan.nil s'))

lemma partial_Qmono (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (Xs : Finset α) (πs : α → ℝ) (hst : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (l : List α) (s : Alg3State α) (hpart : Alg3Partial ε w I₁ I₂ Xs πs l s) :
    Q ε w I₁ I₂ Xs πs s ∧ ∀ e', utility ε w I₂ s.X s.π e' ≤ utility ε w I₂ Xs πs e' := by
  obtain ⟨B, hB1, hB2⟩ := (AuctionMatroidInt.lemma_5_4 ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂).1 Xs πs hst
  have hQ0 : Q ε w I₁ I₂ Xs πs ⟨Xs, Xs, πs⟩ := ⟨Finset.Subset.refl _, Finset.Subset.refl _,
    ⟨B, hB1, hB2⟩, fun _ _ => rfl⟩
  have hpart0 : Alg3Partial ε w I₁ I₂ Xs πs [] ⟨Xs, Xs, πs⟩ :=
    ⟨List.nodup_nil, by simp, Alg3Scan.nil _⟩
  obtain ⟨hnd, hnot, hscan⟩ := hpart
  exact scan_Q ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs hst l _ _ hscan [] hpart0
    (by simpa using hnd) hnot hQ0

end AuctionMatroidInt.Dev.L56

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L54
  AuctionMatroidInt.Dev.L56 AuctionMatroidInt.Dev.L51 AuctionMatroidInt.Dev.Span

theorem chk_lemma_5_6 {α : Type*} [Fintype α] [DecidableEq α] (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₁ : CombOpt.MatroidPolytope.IsMatroid I₁) (hI₂ : CombOpt.MatroidPolytope.IsMatroid I₂)
    (hL₁ : Loopless I₁) (hL₂ : Loopless I₂)
    (Xs : Finset α) (πs : α → ℝ) (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (s' : Alg3State α) (hround : Alg3Round ε w I₁ I₂ Xs πs s')
    (e : α) (he : e ∉ s'.Y)
    (hbase : ∃ B, IsMaxBase I₁ (utility ε w I₂ Xs πs) B ∧ insert e s'.Y ⊆ B) :
    utility ε w I₂ s'.X s'.π e ≤ utility ε w I₂ Xs πs e / (1 + ε) := by
  have hpos : (0 : ℝ) < 1 + ε := by linarith
  obtain ⟨l, hnd, hmem, hscan⟩ := hround
  -- the whole round as a partial configuration
  have hpartfull : Alg3Partial ε w I₁ I₂ Xs πs l s' :=
    ⟨hnd, fun x hx => (hmem x).mp hx, hscan⟩
  obtain ⟨⟨hQ1, _, _, _⟩, hmono⟩ := partial_Qmono ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs
    hstart l s' hpartfull
  have hexs : e ∉ Xs := fun h => he (hQ1 h)
  by_cases hq0 : utility ε w I₂ Xs πs e ≤ 0
  · have : utility ε w I₂ Xs πs e ≤ utility ε w I₂ Xs πs e / (1 + ε) := by
      rw [le_div_iff₀ hpos]; nlinarith
    exact (hmono e).trans this
  push_neg at hq0
  have helmem : e ∈ l := (hmem e).mpr hexs
  obtain ⟨l1, l2, s1, s2, hl, h1, h2, h3⟩ := scan_decomp ε w I₁ I₂ Xs πs l _ _ hscan e helmem
  subst hl
  have hnd' := List.nodup_append.mp hnd
  have hpart1 : Alg3Partial ε w I₁ I₂ Xs πs l1 s1 := by
    refine ⟨hnd'.1, fun x hx => (hmem x).mp (List.mem_append_left _ hx), h1⟩
  obtain ⟨hQ1', hmono1⟩ := partial_Qmono ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs hstart l1 s1
    hpart1
  -- s1.Y ⊆ s'.Y
  have hYmono : s1.Y ⊆ s'.Y :=
    scan_Y_mono ε w I₁ I₂ Xs πs (e :: l2) s1 s' (Alg3Scan.cons e l2 s1 s2 s' h2 h3)
  have hnd1 : (l1 ++ [e]).Nodup := by
    have := hnd
    rw [List.nodup_append] at this ⊢
    refine ⟨hnd'.1, by simp, ?_⟩
    intro a ha b hb
    have hb' : b = e := by simpa using hb
    rw [hb']
    exact hnd'.2.2 a ha e (List.mem_cons_self)
  have hpart2 : Alg3Partial ε w I₁ I₂ Xs πs (l1 ++ [e]) s2 :=
    partial_snoc ε w I₁ I₂ Xs πs l1 e s1 s2 hpart1 h2 hnd1 hexs
  rcases h2 with ⟨hc, hex⟩ | ⟨hnc, hs21⟩
  · -- Lines 7-14 executed: e would be in Y
    exfalso
    have : e ∈ s2.Y := by rw [hex.1]; exact Finset.mem_insert_self _ _
    exact he (scan_Y_mono ε w I₁ I₂ Xs πs l2 _ _ h3 this)
  · -- not executed: the condition failed
    rw [hs21] at h3 hpart2
    have hne : utility ε w I₂ s1.X s1.π e ≠ utility ε w I₂ Xs πs e := by
      intro heq
      apply hnc
      refine ⟨heq, hq0, ?_⟩
      obtain ⟨B, hB1, hB2⟩ := hbase
      exact ⟨B, hB1, (Finset.insert_subset_insert e hYmono).trans hB2⟩
    have hlt : utility ε w I₂ s1.X s1.π e < utility ε w I₂ Xs πs e :=
      lt_of_le_of_ne (hmono1 e) hne
    have hle := lambda_two ε hε _ _ (inLambda_roundUp ε _) (inLambda_roundUp ε _) hlt
    -- the rest of the scan only decreases utilities
    have hrest := (scan_Q ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ Xs πs hstart l2 s1 s' h3
      (l1 ++ [e]) hpart2 (by simpa using hnd)
      (fun x hx => (hmem x).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) hQ1').2 e
    exact hrest.trans hle

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_5_6 := @AuctionMatroidInt.chk_lemma_5_6
