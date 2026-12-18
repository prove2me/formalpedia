-- Prove2me | solution 1 for IdentifyControl.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:39:30.287508+00:00
-- url     : https://prove2.me/submissions/fb02ea82-cc7c-4146-8d72-bfbc432336d3

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_74.hex_e8.Def_IdentifyControl_Polymatroid
import Definitions.hex_7a.hex_5f.Def_PolyContract_IsRankFunction

set_option autoImplicit false

-- ===== Solutions/IC51a.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

/-! # Theorem 5.1, part A: separators, components, and the easy implications -/

namespace IC51

variable {E : Type} [Fintype E] [DecidableEq E]

lemma sep_univ (f : Finset E → ℝ) (h0 : f ∅ = 0) : IsSeparator f Finset.univ := by
  unfold IsSeparator; simp [h0]

lemma sep_compl (f : Finset E → ℝ) {T : Finset E} (h : IsSeparator f T) :
    IsSeparator f (Finset.univ \ T) := by
  unfold IsSeparator at *
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]
  linarith

lemma compl_ge (f : Finset E → ℝ) (hs : NonmonotoneSubmod.Shared.Submodular f) (h0 : f ∅ = 0)
    (T : Finset E) : f Finset.univ ≤ f T + f (Finset.univ \ T) := by
  have := hs T (Finset.univ \ T)
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ T), Finset.inter_sdiff_self, h0] at this
  linarith

lemma sep_inter (f : Finset E → ℝ) (hs : NonmonotoneSubmod.Shared.Submodular f) (h0 : f ∅ = 0)
    {A B : Finset E} (hA : IsSeparator f A) (hB : IsSeparator f B) : IsSeparator f (A ∩ B) := by
  unfold IsSeparator at *
  have h1 := hs A B
  have h2 := hs (Finset.univ \ A) (Finset.univ \ B)
  have e1 : (Finset.univ \ A) ∪ (Finset.univ \ B) = Finset.univ \ (A ∩ B) := by
    ext; simp; tauto
  have e2 : (Finset.univ \ A) ∩ (Finset.univ \ B) = Finset.univ \ (A ∪ B) := by
    ext; simp
  rw [e1, e2] at h2
  have h3 := compl_ge f hs h0 (A ∪ B)
  have h4 := compl_ge f hs h0 (A ∩ B)
  linarith

lemma sep_inf (f : Finset E → ℝ) (hs : NonmonotoneSubmod.Shared.Submodular f) (h0 : f ∅ = 0)
    (F : Finset (Finset E)) (hF : ∀ T ∈ F, IsSeparator f T) : IsSeparator f (F.inf id) := by
  induction F using Finset.induction_on with
  | empty => simpa using sep_univ f h0
  | insert T F hT ih =>
    rw [Finset.inf_insert]
    exact sep_inter f hs h0 (hF T (Finset.mem_insert_self _ _))
      (ih (fun T' h' => hF T' (Finset.mem_insert_of_mem h')))

lemma mem_comp {f : Finset E → ℝ} {e e' : E} : e' ∈ componentOf f e ↔ SameComponent f e e' := by
  unfold componentOf; simp

lemma comp_sep (f : Finset E → ℝ) (hs : NonmonotoneSubmod.Shared.Submodular f) (h0 : f ∅ = 0)
    (e : E) : IsSeparator f (componentOf f e) := by
  classical
  let F : Finset (Finset E) := Finset.univ.filter (fun T => IsSeparator f T ∧ e ∈ T)
  have : componentOf f e = F.inf id := by
    ext e'
    rw [mem_comp, Finset.mem_inf]
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, id]
    constructor
    · intro h T hT; exact h T hT.1 hT.2
    · intro h T hT he; exact h T ⟨hT, he⟩
  rw [this]
  exact sep_inf f hs h0 F (fun T hT => (Finset.mem_filter.1 hT).2.1)

lemma same_refl (f : Finset E → ℝ) (e : E) : SameComponent f e e := fun _ _ h => h

lemma same_symm (f : Finset E → ℝ) {e e' : E} (h : SameComponent f e e') : SameComponent f e' e := by
  intro T hT he'
  by_contra he
  have := h _ (sep_compl f hT) (by simpa using he)
  simp at this
  exact this he'

lemma same_trans (f : Finset E → ℝ) {a b c : E} (h1 : SameComponent f a b) (h2 : SameComponent f b c) :
    SameComponent f a c := fun T hT ha => h2 T hT (h1 T hT ha)

lemma comp_eq (f : Finset E → ℝ) {e e' : E} (h : e' ∈ componentOf f e) :
    componentOf f e' = componentOf f e := by
  rw [mem_comp] at h
  ext z
  rw [mem_comp, mem_comp]
  exact ⟨fun h' => same_trans f h h', fun h' => same_trans f (same_symm f h) h'⟩

lemma base_sep {f : Finset E → ℝ} {x : E → ℝ} (hx : x ∈ baseP f) {T : Finset E}
    (hT : IsSeparator f T) : ∑ e ∈ T, x e = f T := by
  obtain ⟨-, hle, hsum⟩ := hx
  have h1 := hle T
  have h2 := hle (Finset.univ \ T)
  have h3 : ∑ e ∈ T, x e + ∑ e ∈ Finset.univ \ T, x e = ∑ e, x e := by
    rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ T)
  unfold IsSeparator at hT
  linarith

/-- condition (iii) in the form `|Eᵢ ∖ S| ≤ 1` -/
lemma cond_iff (S C : Finset E) :
    ((C.card : ℤ) - 1 ≤ ((S ∩ C).card : ℤ)) ↔ (C \ S).card ≤ 1 := by
  have := Finset.card_sdiff_add_card_inter C S
  rw [Finset.inter_comm]
  omega

lemma unique_out {S C : Finset E} (h : (C \ S).card ≤ 1) {a b : E} (ha : a ∈ C) (haS : a ∉ S)
    (hb : b ∈ C) (hbS : b ∉ S) : a = b := by
  by_contra hab
  have : ({a, b} : Finset E) ⊆ C \ S := by
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [*]
  have := Finset.card_le_card this
  rw [Finset.card_pair hab] at this
  omega

/-- **(iii) ⇒ (ii).** -/
theorem iii_ii (f : Finset E → ℝ) (hf : PolyContract.IsRankFunction f) (S : Finset E)
    (h : ∀ e, (componentOf f e \ S).card ≤ 1) : IsIdentifying (baseP f) S := by
  obtain ⟨hs, h0, -⟩ := hf
  intro x hx x' hx' hne
  by_contra hall
  push Not at hall
  apply hne
  funext e
  by_cases heS : e ∈ S
  · exact hall e heS
  set C := componentOf f e
  have heC : e ∈ C := mem_comp.2 (same_refl f e)
  have h1 := base_sep hx (comp_sep f hs h0 e)
  have h2 := base_sep hx' (comp_sep f hs h0 e)
  rw [← Finset.add_sum_erase _ _ heC] at h1 h2
  have h3 : ∑ z ∈ C.erase e, x z = ∑ z ∈ C.erase e, x' z := by
    apply Finset.sum_congr rfl
    intro z hz
    have hzC := Finset.mem_of_mem_erase hz
    have hze := Finset.ne_of_mem_erase hz
    by_cases hzS : z ∈ S
    · exact hall z hzS
    · exact absurd (unique_out (h e) hzC hzS heC heS) hze
  linarith

/-- **(i) ⇒ (ii)** (as in Theorem 3.2). -/
lemma ctrl_to_id (X : Set (E → ℝ)) (S : Finset E)
    (h : IsControlling X (subgradCosts X) S) : IsIdentifying X S := by
  intro x hx x' hx' hne
  by_contra hcon
  push Not at hcon
  obtain ⟨e0, he0⟩ : ∃ e, x e ≠ x' e := by
    by_contra h'; push Not at h'; exact hne (funext h')
  set a := x e0 - x' e0 with ha_def
  let c : (E → ℝ) → ℝ := fun z => a * z e0
  have hc : c ∈ subgradCosts X := by
    intro y _
    refine ⟨fun e => if e = e0 then a else 0, fun z _ => ?_⟩
    simp [c, ite_mul]
    nlinarith
  obtain ⟨γ, hγ⟩ := h c hc x hx
  have h1 := hγ x' hx'
  have hsum : ∑ e ∈ S, γ e * x e = ∑ e ∈ S, γ e * x' e :=
    Finset.sum_congr rfl (fun e he => by rw [hcon e he])
  have ha : 0 < a * a := mul_self_pos.mpr (sub_ne_zero.mpr he0)
  have h2 : a * x e0 - a * x' e0 = a * a := by rw [ha_def]; ring
  simp only [c] at h1
  linarith

/-- **(iii) ⇒ (i).** -/
theorem iii_i (f : Finset E → ℝ) (hf : PolyContract.IsRankFunction f) (S : Finset E)
    (h : ∀ e, (componentOf f e \ S).card ≤ 1) :
    IsControlling (baseP f) (subgradCosts (baseP f)) S := by
  classical
  obtain ⟨hs, h0, -⟩ := hf
  intro c hc xstar hxstar
  obtain ⟨g, hg⟩ := hc xstar hxstar
  -- the value on a component: `g` at its (unique) element outside `S`, if any
  let κ : Finset E → ℝ := fun C => if hC : ∃ e' ∈ C, e' ∉ S then g hC.choose else 0
  let u : E → ℝ := fun e => κ (componentOf f e)
  have hu : ∀ e, e ∉ S → u e = g e := by
    intro e heS
    have hex : ∃ e' ∈ componentOf f e, e' ∉ S := ⟨e, mem_comp.2 (same_refl f e), heS⟩
    simp only [u, κ, dif_pos hex]
    have hspec := hex.choose_spec
    rw [unique_out (h e) hspec.1 hspec.2 (mem_comp.2 (same_refl f e)) heS]
  refine ⟨fun e => if e ∈ S then u e - g e else 0, fun z hz => ?_⟩
  have hsum : ∀ y : E → ℝ, ∑ e ∈ S, (if e ∈ S then u e - g e else 0) * y e =
      ∑ e, (u e - g e) * y e := by
    intro y
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · apply Finset.sum_congr rfl; intro e he; rw [if_pos he]
    · intro e _ he; rw [hu e he, sub_self, zero_mul]
  rw [hsum, hsum]
  -- `∑ u (z - x*) = 0`
  have hzero : ∑ e, u e * (z e - xstar e) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ (componentOf f) (fun e => u e * (z e - xstar e))]
    apply Finset.sum_eq_zero
    intro C _
    by_cases hne : ∃ e0, componentOf f e0 = C
    · obtain ⟨e0, rfl⟩ := hne
      have hfib : Finset.univ.filter (fun e => componentOf f e = componentOf f e0) =
          componentOf f e0 := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro he; rw [← he]; exact mem_comp.2 (same_refl f e)
        · intro he; exact comp_eq f he
      rw [hfib]
      have : ∀ e ∈ componentOf f e0, u e * (z e - xstar e) =
          κ (componentOf f e0) * (z e - xstar e) := by
        intro e he; simp only [u]; rw [comp_eq f he]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_sub_distrib,
        base_sep hz (comp_sep f hs h0 e0), base_sep hxstar (comp_sep f hs h0 e0), sub_self,
        mul_zero]
    · push Not at hne
      apply Finset.sum_eq_zero
      intro e he
      exact absurd (Finset.mem_filter.1 he).2 (hne e)
  have hg' := hg z hz
  have : ∑ e, g e * (z e - xstar e) + ∑ e, (u e - g e) * z e - ∑ e, (u e - g e) * xstar e =
      ∑ e, u e * (z e - xstar e) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _; ring
  linarith

end IC51

end

-- ===== Solutions/IC51b.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

/-! # Theorem 5.1, part B: greedy bases and (ii) ⇒ (iii) -/

namespace IC51

variable {E : Type} [Fintype E] [DecidableEq E]

/-! ### Greedy bases for an injective key `k : E → ℕ` -/

def before (k : E → ℕ) (v : E) : Finset E := Finset.univ.filter (fun u => k u < k v)

lemma mem_before {k : E → ℕ} {u v : E} : u ∈ before k v ↔ k u < k v := by
  unfold before; simp

lemma not_mem_before (k : E → ℕ) (v : E) : v ∉ before k v := by
  rw [mem_before]; exact lt_irrefl _

noncomputable def greedy (f : Finset E → ℝ) (k : E → ℕ) : E → ℝ :=
  fun v => f (insert v (before k v)) - f (before k v)

lemma greedy_le (f : Finset E → ℝ) (hs : NonmonotoneSubmod.Shared.Submodular f) (h0 : f ∅ = 0)
    (k : E → ℕ) (hk : Function.Injective k) (T : Finset E) :
    ∑ e ∈ T, greedy f k e ≤ f T := by
  induction T using Finset.induction_on_max_value k with
  | empty => simp [h0]
  | insert a s has hmax ih =>
    rw [Finset.sum_insert has]
    have hsub : s ⊆ before k a := by
      intro x hx
      rw [mem_before]
      exact lt_of_le_of_ne (hmax x hx) (fun h => has (hk h ▸ hx))
    have h1 := hs (insert a s) (before k a)
    have e1 : insert a s ∪ before k a = insert a (before k a) := by
      rw [Finset.insert_union, Finset.union_eq_right.2 hsub]
    have e2 : insert a s ∩ before k a = s := by
      rw [Finset.insert_inter_of_notMem (not_mem_before k a), Finset.inter_eq_left.2 hsub]
    rw [e1, e2] at h1
    have hg : greedy f k a = f (insert a (before k a)) - f (before k a) := rfl
    linarith

lemma greedy_lower (f : Finset E → ℝ) (k : E → ℕ) (hk : Function.Injective k) (h0 : f ∅ = 0)
    (T : Finset E) (hT : ∀ u ∈ T, ∀ w, k w < k u → w ∈ T) :
    ∑ e ∈ T, greedy f k e = f T := by
  induction T using Finset.induction_on_max_value k with
  | empty => simp [h0]
  | insert a s has hmax ih =>
    have hsl : ∀ u ∈ s, ∀ w, k w < k u → w ∈ s := by
      intro u hu w hw
      rcases Finset.mem_insert.1 (hT u (Finset.mem_insert_of_mem hu) w hw) with h | h
      · exfalso; rw [h] at hw; exact absurd (hmax u hu) (not_le.2 hw)
      · exact h
    have hB : before k a = s := by
      ext w
      rw [mem_before]
      constructor
      · intro hw
        rcases Finset.mem_insert.1 (hT a (Finset.mem_insert_self _ _) w hw) with h | h
        · rw [h] at hw; exact absurd hw (lt_irrefl _)
        · exact h
      · intro hw
        exact lt_of_le_of_ne (hmax w hw) (fun h => has (hk h ▸ hw))
    rw [Finset.sum_insert has, ih hsl]
    unfold greedy
    rw [hB]
    ring

lemma greedy_mem (f : Finset E → ℝ) (hf : PolyContract.IsRankFunction f) (k : E → ℕ)
    (hk : Function.Injective k) : greedy f k ∈ baseP f := by
  obtain ⟨hs, h0, hm⟩ := hf
  refine ⟨fun e => ?_, greedy_le f hs h0 k hk, ?_⟩
  · unfold greedy
    have := hm _ _ (Finset.subset_insert e (before k e))
    linarith
  · exact greedy_lower f k hk h0 Finset.univ (fun _ _ w _ => Finset.mem_univ w)

/-! ### Keys from levels -/

noncomputable def key (lv : E → ℕ) : E → ℕ :=
  fun v => lv v * Fintype.card E + (Fintype.equivFin E v : ℕ)

lemma key_lt {lv : E → ℕ} {u v : E} (h : lv u < lv v) : key lv u < key lv v := by
  unfold key
  have h1 := (Fintype.equivFin E u).isLt
  have h2 : (lv u + 1) * Fintype.card E ≤ lv v * Fintype.card E := Nat.mul_le_mul_right _ h
  nlinarith

lemma lv_le {lv : E → ℕ} {u v : E} (h : key lv u < key lv v) : lv u ≤ lv v := by
  by_contra h'
  push Not at h'
  exact absurd (key_lt h') (not_lt.2 h.le)

lemma key_inj (lv : E → ℕ) : Function.Injective (key lv) := by
  intro u v h
  have h1 : lv u = lv v := by
    rcases lt_trichotomy (lv u) (lv v) with h' | h' | h'
    · exact absurd h (ne_of_lt (key_lt h'))
    · exact h'
    · exact absurd h.symm (ne_of_lt (key_lt h'))
  unfold key at h
  rw [h1] at h
  have : (Fintype.equivFin E u : ℕ) = Fintype.equivFin E v := by omega
  exact (Fintype.equivFin E).injective (Fin.ext this)

lemma key_lt_iff_same {lv : E → ℕ} {u v : E} (h : lv u = lv v) :
    key lv u < key lv v ↔ (Fintype.equivFin E u : ℕ) < Fintype.equivFin E v := by
  unfold key; rw [h]; omega

/-! ### The adjacent swap -/

noncomputable def ind (a b : E) (v : E) : ℝ := (if v = a then 1 else 0) - (if v = b then 1 else 0)

/-- Two greedy bases whose difference is `c (χ_a − χ_b)`. -/
lemma swap_pair (f : Finset E → ℝ) (hf : PolyContract.IsRankFunction f) {a b : E} (hab : a ≠ b)
    (P : Finset E) (haP : a ∉ P) (hbP : b ∉ P) :
    ∃ z ∈ baseP f, ∃ z' ∈ baseP f, ∀ v, z v - z' v =
      (f (insert a P) + f (insert b P) - f P - f (insert a (insert b P))) * ind a b v := by
  classical
  let l1 : E → ℕ := fun v => if v ∈ P then 0 else if v = a then 1 else if v = b then 2 else 3
  let l2 : E → ℕ := fun v => if v ∈ P then 0 else if v = b then 1 else if v = a then 2 else 3
  have hl1a : l1 a = 1 := by simp [l1, haP]
  have hl1b : l1 b = 2 := by simp [l1, hbP, Ne.symm hab]
  have hl2a : l2 a = 2 := by simp [l2, haP, hab]
  have hl2b : l2 b = 1 := by simp [l2, hbP]
  have hlP1 : ∀ v, v ∈ P ↔ l1 v = 0 := by
    intro v; simp only [l1]; split_ifs with h1 <;> simp [h1]
  have hlP2 : ∀ v, v ∈ P ↔ l2 v = 0 := by
    intro v; simp only [l2]; split_ifs with h1 <;> simp [h1]
  have hl1le : ∀ v, l1 v ≤ 3 := by intro v; simp only [l1]; split_ifs <;> omega
  have hl2le : ∀ v, l2 v ≤ 3 := by intro v; simp only [l2]; split_ifs <;> omega
  have hl1_1 : ∀ v, l1 v = 1 → v = a := by
    intro v h; simp only [l1] at h; split_ifs at h <;> first | assumption | omega
  have hl1_2 : ∀ v, l1 v = 2 → v = b := by
    intro v h; simp only [l1] at h; split_ifs at h <;> first | assumption | omega
  have hl2_1 : ∀ v, l2 v = 1 → v = b := by
    intro v h; simp only [l2] at h; split_ifs at h <;> first | assumption | omega
  have hl2_2 : ∀ v, l2 v = 2 → v = a := by
    intro v h; simp only [l2] at h; split_ifs at h <;> first | assumption | omega
  have hl12 : ∀ v, v ≠ a → v ≠ b → l1 v = l2 v := by
    intro v hva hvb; simp only [l1, l2, if_neg hva, if_neg hvb]
  -- the `before` sets
  have bef1a : before (key l1) a = P := by
    ext u; rw [mem_before, hlP1]
    constructor
    · intro h
      have := lv_le h
      rw [hl1a] at this
      rcases Nat.lt_or_ge (l1 u) 1 with h' | h'
      · omega
      · have hu : u = a := hl1_1 u (by omega)
        rw [hu] at h; exact absurd h (lt_irrefl _)
    · intro h; apply key_lt; rw [h, hl1a]; omega
  have bef2b : before (key l2) b = P := by
    ext u; rw [mem_before, hlP2]
    constructor
    · intro h
      have := lv_le h
      rw [hl2b] at this
      rcases Nat.lt_or_ge (l2 u) 1 with h' | h'
      · omega
      · have hu : u = b := hl2_1 u (by omega)
        rw [hu] at h; exact absurd h (lt_irrefl _)
    · intro h; apply key_lt; rw [h, hl2b]; omega
  have bef1b : before (key l1) b = insert a P := by
    ext u; rw [mem_before, Finset.mem_insert, hlP1]
    constructor
    · intro h
      have := lv_le h
      rw [hl1b] at this
      rcases Nat.lt_or_ge (l1 u) 2 with h' | h'
      · rcases Nat.lt_or_ge (l1 u) 1 with h'' | h''
        · right; omega
        · left; exact hl1_1 u (by omega)
      · have hu : u = b := hl1_2 u (by omega)
        rw [hu] at h; exact absurd h (lt_irrefl _)
    · rintro (h | h)
      · rw [h]; apply key_lt; rw [hl1a, hl1b]; omega
      · apply key_lt; rw [h, hl1b]; omega
  have bef2a : before (key l2) a = insert b P := by
    ext u; rw [mem_before, Finset.mem_insert, hlP2]
    constructor
    · intro h
      have := lv_le h
      rw [hl2a] at this
      rcases Nat.lt_or_ge (l2 u) 2 with h' | h'
      · rcases Nat.lt_or_ge (l2 u) 1 with h'' | h''
        · right; omega
        · left; exact hl2_1 u (by omega)
      · have hu : u = a := hl2_2 u (by omega)
        rw [hu] at h; exact absurd h (lt_irrefl _)
    · rintro (h | h)
      · rw [h]; apply key_lt; rw [hl2a, hl2b]; omega
      · apply key_lt; rw [h, hl2a]; omega
  have befv : ∀ v, v ≠ a → v ≠ b → before (key l1) v = before (key l2) v := by
    intro v hva hvb
    ext u
    rw [mem_before, mem_before]
    have hv12 := hl12 v hva hvb
    have hv1 : l1 v = 0 ∨ l1 v = 3 := by
      have := hl1le v
      rcases Nat.lt_or_ge (l1 v) 1 with h | h
      · left; omega
      · rcases Nat.lt_or_ge (l1 v) 3 with h' | h'
        · exfalso
          rcases Nat.lt_or_ge (l1 v) 2 with h'' | h''
          · exact hva (hl1_1 v (by omega))
          · exact hvb (hl1_2 v (by omega))
        · right; omega
    by_cases hu : u = a ∨ u = b
    · have hu1 : l1 u = 1 ∨ l1 u = 2 := by rcases hu with rfl | rfl <;> simp [hl1a, hl1b]
      have hu2 : l2 u = 1 ∨ l2 u = 2 := by rcases hu with rfl | rfl <;> simp [hl2a, hl2b]
      rcases hv1 with hv | hv
      · constructor
        · intro h; have := lv_le h; omega
        · intro h; have := lv_le h; omega
      · constructor
        · intro _; apply key_lt; omega
        · intro _; apply key_lt; omega
    · push Not at hu
      have hu12 := hl12 u hu.1 hu.2
      unfold key; rw [hu12, hv12]
  have hz := greedy_mem f hf (key l1) (key_inj l1)
  have hz' := greedy_mem f hf (key l2) (key_inj l2)
  refine ⟨_, hz, _, hz', fun v => ?_⟩
  unfold greedy ind
  by_cases hva : v = a
  · subst hva
    rw [bef1a, bef2a, if_pos rfl, if_neg hab]
    ring
  · by_cases hvb : v = b
    · subst hvb
      rw [bef1b, bef2b, if_neg hva, if_pos rfl, Finset.insert_comm]
      ring
    · rw [befv v hva hvb, if_neg hva, if_neg hvb]
      ring

/-! ### Modularity across a cut gives a separator -/

lemma modular_sep (f : Finset E → ℝ) (h0 : f ∅ = 0) (A : Finset E)
    (hA : ∀ a ∈ A, ∀ b ∉ A, ∀ P : Finset E, a ∉ P → b ∉ P →
      f (insert a P) + f (insert b P) = f P + f (insert a (insert b P))) :
    IsSeparator f A := by
  have marg : ∀ X : Finset E, X ⊆ A → ∀ Y : Finset E, (∀ y ∈ Y, y ∉ A) → ∀ b, b ∉ A → b ∉ Y →
      f (insert b (X ∪ Y)) - f (X ∪ Y) = f (insert b Y) - f Y := by
    intro X
    induction X using Finset.induction_on with
    | empty => intro _ Y _ b _ _; simp
    | insert a X0 ha ih =>
      intro hX Y hY b hbA hbY
      have haA : a ∈ A := hX (Finset.mem_insert_self _ _)
      have hX0 : X0 ⊆ A := fun x hx => hX (Finset.mem_insert_of_mem hx)
      have haP : a ∉ X0 ∪ Y := by
        rw [Finset.mem_union]; rintro (h | h)
        · exact ha h
        · exact hY a h haA
      have hbP : b ∉ X0 ∪ Y := by
        rw [Finset.mem_union]; rintro (h | h)
        · exact hbA (hX0 h)
        · exact hbY h
      have key := hA a haA b hbA (X0 ∪ Y) haP hbP
      rw [Finset.insert_union, Finset.insert_comm]
      have := ih hX0 Y hY b hbA hbY
      linarith
  have add : ∀ Y : Finset E, (∀ y ∈ Y, y ∉ A) → f (A ∪ Y) = f A + f Y := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => intro _; simp [h0]
    | insert b Y0 hb ih =>
      intro hY
      have hbA : b ∉ A := hY b (Finset.mem_insert_self _ _)
      have hY0 : ∀ y ∈ Y0, y ∉ A := fun y hy => hY y (Finset.mem_insert_of_mem hy)
      have := marg A (le_refl _) Y0 hY0 b hbA hb
      rw [Finset.union_insert]
      have := ih hY0
      linarith
  unfold IsSeparator
  have := add (Finset.univ \ A) (fun y hy => (Finset.mem_sdiff.1 hy).2)
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ A)] at this
  linarith

/-! ### Directions of `B(f)` -/

def Dir (f : Finset E → ℝ) (d : E → ℝ) : Prop :=
  ∃ z ∈ baseP f, ∃ z' ∈ baseP f, ∀ e, d e = z e - z' e

lemma baseP_convex {f : Finset E → ℝ} {z z' : E → ℝ} (hz : z ∈ baseP f) (hz' : z' ∈ baseP f)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (fun e => (1 - t) * z e + t * z' e) ∈ baseP f := by
  obtain ⟨a1, a2, a3⟩ := hz
  obtain ⟨b1, b2, b3⟩ := hz'
  refine ⟨fun e => ?_, fun T => ?_, ?_⟩
  · have := a1 e; have := b1 e
    have : 0 ≤ 1 - t := by linarith
    positivity
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := a2 T; have := b2 T
    nlinarith
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [a3, b3]; ring

lemma dir_congr {f : Finset E → ℝ} {d d' : E → ℝ} (h : Dir f d) (he : ∀ e, d' e = d e) : Dir f d' := by
  obtain ⟨z, hz, z', hz', hd⟩ := h
  exact ⟨z, hz, z', hz', fun e => by rw [he, hd]⟩

lemma dir_scale {f : Finset E → ℝ} {d : E → ℝ} (h : Dir f d) {t : ℝ} (ht : |t| ≤ 1) :
    Dir f (fun e => t * d e) := by
  obtain ⟨z, hz, z', hz', hd⟩ := h
  rcases le_total 0 t with h0 | h0
  · have ht1 : t ≤ 1 := by rw [abs_of_nonneg h0] at ht; exact ht
    refine ⟨z, hz, _, baseP_convex hz hz' h0 ht1, fun e => ?_⟩
    show t * d e = _
    rw [hd]; ring
  · have ht1 : -t ≤ 1 := by rw [abs_of_nonpos h0] at ht; exact ht
    refine ⟨z', hz', _, baseP_convex hz' hz (by linarith) ht1, fun e => ?_⟩
    show t * d e = _
    rw [hd]; ring

lemma dir_mid {f : Finset E → ℝ} {d1 d2 : E → ℝ} (h1 : Dir f d1) (h2 : Dir f d2) :
    Dir f (fun e => (d1 e + d2 e) / 2) := by
  obtain ⟨z1, hz1, z1', hz1', hd1⟩ := h1
  obtain ⟨z2, hz2, z2', hz2', hd2⟩ := h2
  refine ⟨_, baseP_convex hz1 hz2 (t := 1 / 2) (by norm_num) (by norm_num), _,
    baseP_convex hz1' hz2' (t := 1 / 2) (by norm_num) (by norm_num), fun e => ?_⟩
  show (d1 e + d2 e) / 2 = _
  rw [hd1, hd2]; ring

/-- `e` is reachable from `e₀` by a direction of `B(f)` -/
def InQ (f : Finset E → ℝ) (e0 e : E) : Prop :=
  e = e0 ∨ ∃ μ : ℝ, μ ≠ 0 ∧ Dir f (fun v => μ * ind e0 e v)

lemma ind_add (a b c : E) (v : E) : ind a b v + ind b c v = ind a c v := by
  unfold ind; ring

lemma normalize {f : Finset E → ℝ} {a b : E} {μ : ℝ} (hμ : μ ≠ 0)
    (h : Dir f (fun v => μ * ind a b v)) {ν : ℝ} (hν : |ν| ≤ |μ|) :
    Dir f (fun v => ν * ind a b v) := by
  have ht : |ν / μ| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hμ)]; exact hν
  refine dir_congr (dir_scale h ht) (fun v => ?_)
  field_simp

lemma Q_step {f : Finset E → ℝ} {e0 e e' : E} (hQ : InQ f e0 e) {c : ℝ} (hc : c ≠ 0)
    (hd : Dir f (fun v => c * ind e e' v)) : InQ f e0 e' := by
  rcases hQ with rfl | ⟨μ, hμ, hdμ⟩
  · exact Or.inr ⟨c, hc, hd⟩
  · right
    set ν := min |μ| |c| with hν
    have hνpos : 0 < ν := lt_min (abs_pos.2 hμ) (abs_pos.2 hc)
    have h1 := normalize hμ hdμ (ν := ν) (by rw [abs_of_pos hνpos]; exact min_le_left _ _)
    have h2 := normalize hc hd (ν := ν) (by rw [abs_of_pos hνpos]; exact min_le_right _ _)
    refine ⟨ν / 2, by positivity, dir_congr (dir_mid h1 h2) (fun v => ?_)⟩
    rw [← ind_add e0 e e' v]; ring

/-- **(ii) ⇒ (iii).** -/
theorem ii_iii (f : Finset E → ℝ) (hf : PolyContract.IsRankFunction f) (S : Finset E)
    (hid : IsIdentifying (baseP f) S) : ∀ e, (componentOf f e \ S).card ≤ 1 := by
  classical
  intro e
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hgt
  rw [Finset.mem_sdiff] at ha hb
  have hsame : SameComponent f a b :=
    same_trans f (same_symm f (mem_comp.1 ha.1)) (mem_comp.1 hb.1)
  let A : Finset E := Finset.univ.filter (fun x => InQ f a x)
  have hsep : IsSeparator f A := by
    apply modular_sep f hf.2.1 A
    intro x hx y hy P hxP hyP
    by_contra hneq
    have hxQ : InQ f a x := (Finset.mem_filter.1 hx).2
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    obtain ⟨z, hz, z', hz', hd⟩ := swap_pair f hf hxy P hxP hyP
    have hc : f (insert x P) + f (insert y P) - f P - f (insert x (insert y P)) ≠ 0 := by
      intro h0; apply hneq; linarith
    have := Q_step hxQ hc ⟨z, hz, z', hz', fun v => (hd v).symm⟩
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩)
  have hbQ : InQ f a b := by
    have := hsame A hsep (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩)
    exact (Finset.mem_filter.1 this).2
  rcases hbQ with h | ⟨μ, hμ, z, hz, z', hz', hd⟩
  · exact hab h.symm
  · have hne : z ≠ z' := by
      intro h
      have := hd a
      rw [h, sub_self] at this
      simp [ind, hab, hμ] at this
    obtain ⟨s, hsS, hs⟩ := hid z hz z' hz' hne
    apply hs
    have hsa : s ≠ a := fun h => ha.2 (h ▸ hsS)
    have hsb : s ≠ b := fun h => hb.2 (h ▸ hsS)
    have := hd s
    simp [ind, hsa, hsb] at this
    linarith

/-- **Theorem 5.1.** -/
theorem main (f : Finset E → ℝ) (hf : PolyContract.IsRankFunction f) (S : Finset E) :
    (IsControlling (baseP f) (subgradCosts (baseP f)) S ↔ IsIdentifying (baseP f) S) ∧
      (IsIdentifying (baseP f) S ↔
        ∀ e : E, ((componentOf f e).card : ℤ) - 1 ≤ ((S ∩ componentOf f e).card : ℤ)) := by
  have h3 : (∀ e : E, ((componentOf f e).card : ℤ) - 1 ≤ ((S ∩ componentOf f e).card : ℤ)) ↔
      ∀ e, (componentOf f e \ S).card ≤ 1 := forall_congr' (fun e => cond_iff S _)
  rw [h3]
  refine ⟨⟨ctrl_to_id _ S, fun h => iii_i f hf S (ii_iii f hf S h)⟩,
    ⟨ii_iii f hf S, iii_ii f hf S⟩⟩

end IC51

end


open IdentifyControl in
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf : PolyContract.IsRankFunction f) (S : Finset E) :
    (IsControlling (baseP f) (subgradCosts (baseP f)) S ↔ IsIdentifying (baseP f) S) ∧
      (IsIdentifying (baseP f) S ↔
        ∀ e : E, ((componentOf f e).card : ℤ) - 1 ≤ ((S ∩ componentOf f e).card : ℤ)) :=
  IC51.main f hf S
