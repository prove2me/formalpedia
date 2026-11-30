-- Prove2me | solution 1 for RecoveryStorage3SUM.Rainbow.rainbow_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:17.577045+00:00
-- url     : https://prove2.me/submissions/80071d25-5a2e-42df-a5aa-f1fd1819d557

import Mathlib
import Definitions.hex_d1.hex_2b.Def_RecoveryStorage3SUM_Rainbow

set_option autoImplicit false

namespace RS3_V2
open RecoveryStorage3SUM.Rainbow Finset
open Classical

lemma cp_zero (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (s : ℕ) :
    chainPt P g hs s 0 = s := rfl

lemma cp_succ (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (s j : ℕ) (h : j < t) :
    chainPt P g hs s (j + 1) = hstep P g (hs ⟨j, h⟩) (chainPt P g hs s j) := by
  rw [chainPt, dif_pos h]

lemma hstep_lt {P : ℕ} (hP0 : 0 < P) (g : ℕ → ℕ) (ab : ℕ × ℕ) (x : ℕ) : hstep P g ab x < P :=
  Nat.mod_lt _ hP0

lemma cp_lt {P : ℕ} (hP0 : 0 < P) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (s : ℕ) (hs0 : s < P) :
    ∀ j, chainPt P g hs s j < P
  | 0 => hs0
  | j + 1 => by
    rw [chainPt]
    split_ifs with h
    · exact hstep_lt hP0 g _ _
    · exact cp_lt hP0 g hs s hs0 j

lemma cp_update_le (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (c : Fin t) (ab : ℕ × ℕ)
    (s : ℕ) : ∀ j, j ≤ c.val → chainPt P g (Function.update hs c ab) s j = chainPt P g hs s j
  | 0, _ => rfl
  | j + 1, hj => by
    have hjt : j < t := by omega
    rw [cp_succ P g _ s j hjt, cp_succ P g _ s j hjt, cp_update_le P g hs c ab s j (by omega)]
    congr 1
    apply Function.update_of_ne
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

lemma cp_update_succ (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (c : Fin t) (ab : ℕ × ℕ)
    (s : ℕ) :
    chainPt P g (Function.update hs c ab) s (c.val + 1) = hstep P g ab (chainPt P g hs s c.val) := by
  rw [cp_succ P g _ s c.val c.isLt, cp_update_le P g hs c ab s c.val le_rfl]
  simp

lemma merge_exists (x x' : ℕ → ℕ) (j : ℕ) : ∀ t, j ≤ t → x j ≠ x' j → x t = x' t →
    ∃ c, j ≤ c ∧ c < t ∧ x c ≠ x' c ∧ x (c + 1) = x' (c + 1)
  | 0, hj, hne, heq => by
    have : j = 0 := by omega
    subst this; exact absurd heq hne
  | t + 1, hj, hne, heq => by
    by_cases hjt : j = t + 1
    · subst hjt; exact absurd heq hne
    by_cases hxt : x t = x' t
    · obtain ⟨c, h1, h2, h3, h4⟩ := merge_exists x x' j t (by omega) hne hxt
      exact ⟨c, h1, by omega, h3, h4⟩
    · exact ⟨t, by omega, by omega, hxt, heq⟩

/-! ## The affine kernel -/

lemma cast_inj_lt {P a b : ℕ} (ha : a < P) (hb : b < P) (h : (a : ZMod P) = (b : ZMod P)) :
    a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this

lemma hstep_eq_iff (P : ℕ) (g : ℕ → ℕ) (ab ab' : ℕ × ℕ) (x x' : ℕ) :
    hstep P g ab x = hstep P g ab' x' ↔
      (ab.1 : ZMod P) * (g x : ZMod P) + ab.2 = (ab'.1 : ZMod P) * (g x' : ZMod P) + ab'.2 := by
  unfold hstep
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  exact Iff.rfl

lemma hstep_inj {P : ℕ} (hP : P.Prime) (g : ℕ → ℕ) {x x' : ℕ} (hx : g x < P) (hx' : g x' < P)
    (hne : g x ≠ g x') {ab ab' : ℕ × ℕ} (ha : ab.1 < P) (hb : ab.2 < P) (ha' : ab'.1 < P)
    (hb' : ab'.2 < P) (h1 : hstep P g ab x = hstep P g ab' x)
    (h2 : hstep P g ab x' = hstep P g ab' x') : ab = ab' := by
  have := Fact.mk hP
  rw [hstep_eq_iff] at h1 h2
  have hX : ((g x : ℕ) : ZMod P) ≠ ((g x' : ℕ) : ZMod P) := fun h => hne (cast_inj_lt hx hx' h)
  have hsub : ((ab.1 : ZMod P) - ab'.1) * ((g x : ZMod P) - g x') = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp hsub with h | h
  · have ha1 : (ab.1 : ZMod P) = ab'.1 := sub_eq_zero.mp h
    have hb1 : (ab.2 : ZMod P) = ab'.2 := by linear_combination h1 - (g x : ZMod P) * ha1
    exact Prod.ext (cast_inj_lt ha ha' ha1) (cast_inj_lt hb hb' hb1)
  · exact absurd (sub_eq_zero.mp h) hX

lemma hstep_coll_a {P : ℕ} (hP : P.Prime) (g : ℕ → ℕ) {x x' : ℕ} (hx : g x < P) (hx' : g x' < P)
    (hne : g x ≠ g x') {ab : ℕ × ℕ} (ha : ab.1 < P) (h : hstep P g ab x = hstep P g ab x') :
    ab.1 = 0 := by
  have := Fact.mk hP
  rw [hstep_eq_iff] at h
  have hX : ((g x : ℕ) : ZMod P) ≠ ((g x' : ℕ) : ZMod P) := fun h => hne (cast_inj_lt hx hx' h)
  have hsub : (ab.1 : ZMod P) * ((g x : ZMod P) - g x') = 0 := by linear_combination h
  rcases mul_eq_zero.mp hsub with h | h
  · exact cast_inj_lt ha hP.pos (by simpa using h)
  · exact absurd (sub_eq_zero.mp h) hX

lemma card_b_eq {P : ℕ} (hP : P.Prime) (k w : ℕ) (hw : w < P) :
    ((range P).filter fun b => (k + b) % P = w).card = 1 := by
  have := Fact.mk hP
  rw [card_eq_one]
  refine ⟨((w : ZMod P) - k).val, ?_⟩
  ext b
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hb, hkb⟩
    apply cast_inj_lt hb (ZMod.val_lt _)
    rw [ZMod.natCast_zmod_val]
    have : ((k + b : ℕ) : ZMod P) = w := by rw [← ZMod.natCast_mod, hkb]
    push_cast at this
    linear_combination this
  · rintro rfl
    refine ⟨ZMod.val_lt _, ?_⟩
    apply cast_inj_lt (Nat.mod_lt _ hP.pos) hw
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

lemma card_hstep_eq {P : ℕ} (hP : P.Prime) (g : ℕ → ℕ) (x w : ℕ) (hw : w < P) :
    ((range P ×ˢ range P).filter fun ab => hstep P g ab x = w).card = P := by
  rw [card_filter, sum_product]
  have : ∀ a ∈ range P, (∑ b ∈ range P, if hstep P g (a, b) x = w then 1 else 0) = 1 := by
    intro a _
    rw [← card_filter]
    exact card_b_eq hP (a * g x) w hw
  rw [sum_congr rfl this]
  simp

lemma card_coll_le {P : ℕ} (hP : P.Prime) (g : ℕ → ℕ) {x x' : ℕ} (hx : g x < P) (hx' : g x' < P)
    (hne : g x ≠ g x') :
    ((range P ×ˢ range P).filter fun ab => hstep P g ab x = hstep P g ab x').card ≤ P := by
  calc _ ≤ (({0} : Finset ℕ) ×ˢ range P).card := by
        apply card_le_card
        intro ab hab
        simp only [mem_filter, mem_product, mem_range] at hab
        simp only [mem_product, mem_singleton, mem_range]
        exact ⟨hstep_coll_a hP g hx hx' hne hab.1.1 hab.2, hab.1.2⟩
    _ = P := by simp

lemma card_pair_le_one {P : ℕ} (hP : P.Prime) (g : ℕ → ℕ) {x x' : ℕ} (hx : g x < P)
    (hx' : g x' < P) (hne : g x ≠ g x') (w w' : ℕ) :
    ((range P ×ˢ range P).filter fun ab => hstep P g ab x = w ∧ hstep P g ab x' = w').card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_product, mem_range] at ha hb
  exact hstep_inj hP g hx hx' hne ha.1.1 ha.1.2 hb.1.1 hb.1.2 (ha.2.1.trans hb.2.1.symm)
    (ha.2.2.trans hb.2.2.symm)

lemma card_gcoll_le {P : ℕ} (hP : P.Prime) (g : ℕ → ℕ) {x x' : ℕ} (hx : g x < P)
    (hx' : g x' < P) (hne : g x ≠ g x') :
    ((range P ×ˢ range P).filter fun ab => g (hstep P g ab x) = g (hstep P g ab x')).card ≤
      collCount P g := by
  unfold collCount
  apply card_le_card_of_injOn (fun ab => (hstep P g ab x, hstep P g ab x'))
  · intro ab hab
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_range] at hab ⊢
    exact ⟨⟨hstep_lt hP.pos g _ _, hstep_lt hP.pos g _ _⟩, hab.2⟩
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_range, Prod.mk.injEq] at ha hb hab
    exact hstep_inj hP g hx hx' hne ha.1.1 ha.1.2 hb.1.1 hb.1.2 hab.1 hab.2

/-! ## Resampling one coordinate -/

lemma resample_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (F : ι → Finset α)
    (c : ι) (G : (ι → α) → ℝ) :
    ∑ f ∈ Fintype.piFinset F, ∑ a ∈ F c, G (Function.update f c a) =
      (F c).card * ∑ f ∈ Fintype.piFinset F, G f := by
  rw [← sum_product' (f := fun f a => G (Function.update f c a))]
  rw [sum_nbij' (t := Fintype.piFinset F ×ˢ F c) (g := fun p => G p.1)
    (fun p => (Function.update p.1 c p.2, p.1 c)) (fun p => (Function.update p.1 c p.2, p.1 c))]
  · rw [sum_product, mul_sum]
    simp [sum_const]
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
    refine ⟨fun i => ?_, hp.1 c⟩
    by_cases h : i = c
    · subst h; simpa using hp.2
    · rw [Function.update_of_ne h]; exact hp.1 i
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
    refine ⟨fun i => ?_, hp.1 c⟩
    by_cases h : i = c
    · subst h; simpa using hp.2
    · rw [Function.update_of_ne h]; exact hp.1 i
  · intro p _
    simp
  · intro p _
    simp
  · intro p _
    rfl

/-- Counting measure (as a real) of an event in a finite set. -/
noncomputable def cnt {α : Type*} (S : Finset α) (E : α → Prop) : ℝ := ((S.filter E).card : ℝ)

lemma cnt_eq_sum {α : Type*} (S : Finset α) (E : α → Prop) :
    cnt S E = ∑ x ∈ S, if E x then (1 : ℝ) else 0 := by
  rw [cnt, sum_boole]

lemma cnt_eq_card {α : Type*} (S : Finset α) (E : α → Prop) [DecidablePred E] :
    cnt S E = ((S.filter E).card : ℝ) := by
  unfold cnt; congr

lemma cnt_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ cnt S E := Nat.cast_nonneg _

lemma cnt_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    cnt S E ≤ cnt S F := by
  unfold cnt
  have : S.filter E ⊆ S.filter F := by
    intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩
  exact_mod_cast card_le_card this

lemma cnt_congr {α : Type*} (S : Finset α) (A B : α → Prop) (h : ∀ x ∈ S, A x ↔ B x) :
    cnt S A = cnt S B := by
  unfold cnt; congr 2; exact Finset.filter_congr h

lemma cnt_false {α : Type*} (S : Finset α) : cnt S (fun _ => False) = 0 := by
  simp [cnt]

lemma cnt_le_card {α : Type*} (S : Finset α) (E : α → Prop) : cnt S E ≤ S.card := by
  unfold cnt; exact_mod_cast card_filter_le _ _

lemma sum_ite_const {α : Type*} (S : Finset α) (A : α → Prop) [DecidablePred A] (k : ℝ) :
    (∑ x ∈ S, if A x then k else 0) = k * cnt S A := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, cnt_eq_card, mul_comm]

/-- Union bound: an event covered by `B` and the `Q k` (`k ∈ I`). -/
lemma cnt_cover {α κ : Type*} (S : Finset α) (A B : α → Prop) (I : Finset κ) (Q : κ → α → Prop)
    (h : ∀ x ∈ S, A x → B x ∨ ∃ k ∈ I, Q k x) :
    cnt S A ≤ cnt S B + ∑ k ∈ I, cnt S (Q k) := by
  simp only [cnt_eq_sum]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases hA : A x
  · rw [if_pos hA]
    rcases h x hx hA with hB | ⟨k, hk, hQ⟩
    · rw [if_pos hB]
      have : 0 ≤ ∑ k ∈ I, (if Q k x then (1 : ℝ) else 0) :=
        sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
    · have h1 : (1 : ℝ) ≤ ∑ k ∈ I, (if Q k x then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if Q k x then (1 : ℝ) else 0 := by rw [if_pos hQ]
          _ ≤ _ := single_le_sum (f := fun k => if Q k x then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hk
      have : (0 : ℝ) ≤ if B x then 1 else 0 := by split_ifs <;> norm_num
      linarith
  · rw [if_neg hA]
    have : 0 ≤ ∑ k ∈ I, (if Q k x then (1 : ℝ) else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have : (0 : ℝ) ≤ if B x then 1 else 0 := by split_ifs <;> norm_num
    linarith

lemma cnt_split {α : Type*} (S : Finset α) (A L : α → Prop) :
    cnt S A ≤ cnt S (fun x => A x ∧ ¬ L x) + cnt S (fun x => A x ∧ L x) := by
  have := cnt_cover S A (fun x => A x ∧ ¬ L x) ({()} : Finset Unit) (fun _ x => A x ∧ L x)
    (fun x _ hA => by
      by_cases hL : L x
      · exact Or.inr ⟨(), mem_singleton_self _, hA, hL⟩
      · exact Or.inl ⟨hA, hL⟩)
  simpa using this

/-! ## Tables -/

lemma mem_ts {P m t : ℕ} {τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)} (h : τ ∈ tableSpace P m t) :
    (∀ i, τ.1 i < P) ∧ ∀ c, (τ.2 c).1 < P ∧ (τ.2 c).2 < P := by
  unfold tableSpace at h
  simp only [mem_product, Fintype.mem_piFinset, mem_range] at h
  exact ⟨h.1, h.2⟩

lemma resample_hs (P m t : ℕ) (c : Fin t) (G : (Fin m → ℕ) × (Fin t → ℕ × ℕ) → ℝ) :
    ∑ τ ∈ tableSpace P m t, ∑ ab ∈ range P ×ˢ range P, G (τ.1, Function.update τ.2 c ab) =
      ((P : ℝ) * P) * ∑ τ ∈ tableSpace P m t, G τ := by
  unfold tableSpace
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have := resample_pi (fun _ : Fin t => range P ×ˢ range P) c (fun h => G (s, h))
  simpa [card_product] using this

lemma resample_s (P m t : ℕ) (i : Fin m) (G : (Fin m → ℕ) × (Fin t → ℕ × ℕ) → ℝ) :
    ∑ τ ∈ tableSpace P m t, ∑ u ∈ range P, G (Function.update τ.1 i u, τ.2) =
      (P : ℝ) * ∑ τ ∈ tableSpace P m t, G τ := by
  unfold tableSpace
  rw [sum_product_right, sum_product_right, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have := resample_pi (fun _ : Fin m => range P) i (fun s => G (s, h))
  simpa using this

lemma cnt_hs (P m t : ℕ) (c : Fin t) (E : (Fin m → ℕ) × (Fin t → ℕ × ℕ) → Prop) :
    ((P : ℝ) * P) * cnt (tableSpace P m t) E =
      ∑ τ ∈ tableSpace P m t, cnt (range P ×ˢ range P) (fun ab => E (τ.1, Function.update τ.2 c ab)) := by
  rw [cnt_eq_sum, ← resample_hs]
  refine sum_congr rfl fun τ _ => ?_
  rw [cnt_eq_sum]

lemma cnt_s (P m t : ℕ) (i : Fin m) (E : (Fin m → ℕ) × (Fin t → ℕ × ℕ) → Prop) :
    (P : ℝ) * cnt (tableSpace P m t) E =
      ∑ τ ∈ tableSpace P m t, cnt (range P) (fun u => E (Function.update τ.1 i u, τ.2)) := by
  rw [cnt_eq_sum, ← resample_s]
  refine sum_congr rfl fun τ _ => ?_
  rw [cnt_eq_sum]

/-! ## Chain points of a table -/

/-- The column-`j` point of chain `i` of the table `τ`. -/
def X (P : ℕ) (g : ℕ → ℕ) {m t : ℕ} (i : Fin m) (j : ℕ) (τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)) : ℕ :=
  chainPt P g τ.2 (τ.1 i) j

section table
variable {P : ℕ} {g : ℕ → ℕ} {m t : ℕ}

lemma X_lt (hP : P.Prime) {τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)} (hτ : τ ∈ tableSpace P m t)
    (i : Fin m) (j : ℕ) : X P g i j τ < P :=
  cp_lt hP.pos g τ.2 (τ.1 i) ((mem_ts hτ).1 i) j

lemma X_upd_le (τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)) (c : ℕ) (hc : c < t) (ab : ℕ × ℕ) (i : Fin m)
    (j : ℕ) (hj : j ≤ c) : X P g i j (τ.1, Function.update τ.2 ⟨c, hc⟩ ab) = X P g i j τ :=
  cp_update_le P g τ.2 ⟨c, hc⟩ ab (τ.1 i) j hj

lemma X_upd_succ (τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)) (c : ℕ) (hc : c < t) (ab : ℕ × ℕ)
    (i : Fin m) : X P g i (c + 1) (τ.1, Function.update τ.2 ⟨c, hc⟩ ab) = hstep P g ab (X P g i c τ) :=
  cp_update_succ P g τ.2 ⟨c, hc⟩ ab (τ.1 i)

lemma X_upd_self (τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)) (c : ℕ) (hc : c < t) (ab : ℕ × ℕ) (i : Fin m) :
    X P g i c (τ.1, Function.update τ.2 ⟨c, hc⟩ ab) = X P g i c τ :=
  X_upd_le τ c hc ab i c le_rfl

lemma X_supd_self (τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)) (i : Fin m) (u j : ℕ) :
    X P g i j (Function.update τ.1 i u, τ.2) = chainPt P g τ.2 u j := by
  simp [X]

lemma X_supd_ne (τ : (Fin m → ℕ) × (Fin t → ℕ × ℕ)) {i i' : Fin m} (h : i' ≠ i) (u j : ℕ) :
    X P g i' j (Function.update τ.1 i u, τ.2) = X P g i' j τ := by
  simp [X, Function.update_of_ne h]

lemma cnt_R_le (P : ℕ) (p : ℕ × ℕ → Prop) : cnt (range P ×ˢ range P) p ≤ (P : ℝ) * P := by
  have := cnt_le_card (range P ×ˢ range P) p
  rw [card_product, card_range] at this
  exact_mod_cast this

lemma cc_eq (P : ℕ) (g : ℕ → ℕ) :
    (collCount P g : ℝ) = ∑ v ∈ range P, cnt (range P) (fun u => g u = g v) := by
  have : collCount P g = ∑ v ∈ range P, ((range P).filter fun u => g u = g v).card := by
    unfold collCount
    rw [card_filter, sum_product_right]
    exact sum_congr rfl fun v _ => (card_filter _ _).symm
  rw [this]; push_cast
  exact sum_congr rfl fun v _ => (cnt_eq_card _ _).symm

lemma P_le_cc (P : ℕ) (g : ℕ → ℕ) : P ≤ collCount P g := by
  unfold collCount
  have : ((range P).image fun u => (u, u)).card = P := by
    rw [card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  refine le_trans (le_of_eq this.symm) ?_
  apply card_le_card
  intro uv huv
  simp only [mem_image, mem_range] at huv
  obtain ⟨u, hu, rfl⟩ := huv
  simp [hu]

/-- Marginals: each chain point is uniform. -/
lemma XA (hP : P.Prime) (i : Fin m) {x0 : ℕ} (hx0 : x0 < P) (j : ℕ) (hj : j ≤ t) :
    (P : ℝ) * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0) = (tableSpace P m t).card := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.pos
  rcases j with _ | c
  · rw [cnt_s P m t i]
    have : ∀ τ ∈ tableSpace P m t,
        cnt (range P) (fun u => X P g i 0 (Function.update τ.1 i u, τ.2) = x0) = 1 := by
      intro τ _
      simp only [X_supd_self]
      rw [cnt_eq_card]
      show (((range P).filter (fun u => u = x0)).card : ℝ) = 1
      rw [filter_eq', if_pos (mem_range.mpr hx0)]; simp
    rw [sum_congr rfl this]; simp
  · have hc : c < t := by omega
    have key := cnt_hs P m t ⟨c, hc⟩ (fun τ => X P g i (c + 1) τ = x0)
    have : ∀ τ ∈ tableSpace P m t, cnt (range P ×ˢ range P) (fun ab =>
        X P g i (c + 1) (τ.1, Function.update τ.2 ⟨c, hc⟩ ab) = x0) = P := by
      intro τ _
      simp only [X_upd_succ]
      rw [cnt_eq_card]
      exact_mod_cast card_hstep_eq hP g _ x0 hx0
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul] at key
    have : (P : ℝ) * (P * cnt (tableSpace P m t) (fun τ => X P g i (c + 1) τ = x0)) =
        P * (tableSpace P m t).card := by linarith
    exact mul_left_cancel₀ hPpos.ne' this

/-- Collision growth: `P² · #{g x_{i,j} = g x_{i',j}} ≤ (j+1) · cc · N`. -/
lemma Mbound (hP : P.Prime) (hg : ∀ x < P, g x < P) {i i' : Fin m} (hii : i ≠ i') :
    ∀ j ≤ t, (P : ℝ) * P * cnt (tableSpace P m t) (fun τ => g (X P g i j τ) = g (X P g i' j τ)) ≤
      (j + 1) * collCount P g * (tableSpace P m t).card
  | 0, _ => by
    have h1 := cnt_s P m t i (fun τ => g (X P g i 0 τ) = g (X P g i' 0 τ))
    simp only [X_supd_self, X_supd_ne _ hii.symm] at h1
    set f : ℕ → ℝ := fun v => cnt (range P) (fun u => g u = g v) with hf
    have h1' : (P : ℝ) * cnt (tableSpace P m t) (fun τ => g (X P g i 0 τ) = g (X P g i' 0 τ)) =
        ∑ τ ∈ tableSpace P m t, f (τ.1 i') := by
      rw [h1]; rfl
    have h2 := resample_s P m t i' (fun τ => f (τ.1 i'))
    simp only [Function.update_self] at h2
    rw [← h1'] at h2
    rw [sum_const, nsmul_eq_mul, ← cc_eq] at h2
    push_cast
    nlinarith [h2]
  | c + 1, hj => by
    have hc : c < t := by omega
    have ih := Mbound hP hg hii c (by omega)
    rw [cnt_hs P m t ⟨c, hc⟩]
    simp only [X_upd_succ]
    calc _ ≤ ∑ τ ∈ tableSpace P m t,
          ((if g (X P g i c τ) = g (X P g i' c τ) then (P : ℝ) * P else 0) + collCount P g) := by
          apply sum_le_sum
          intro τ hτ
          by_cases hgg : g (X P g i c τ) = g (X P g i' c τ)
          · rw [if_pos hgg]
            have := cnt_R_le P (fun ab => g (hstep P g ab (X P g i c τ)) =
              g (hstep P g ab (X P g i' c τ)))
            have : (0 : ℝ) ≤ collCount P g := Nat.cast_nonneg _
            linarith
          · rw [if_neg hgg, zero_add]
            rw [cnt_eq_card]
            exact_mod_cast card_gcoll_le hP g (hg _ (X_lt hP hτ i c)) (hg _ (X_lt hP hτ i' c)) hgg
      _ = (P : ℝ) * P * cnt (tableSpace P m t) (fun τ => g (X P g i c τ) = g (X P g i' c τ)) +
          collCount P g * (tableSpace P m t).card := by
          rw [sum_add_distrib, sum_ite_const, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by push_cast at ih ⊢; nlinarith [ih]

lemma cnt_pt_le (P x0 : ℕ) : cnt (range P) (fun u => u = x0) ≤ 1 := by
  rw [cnt_eq_card, filter_eq']
  split_ifs <;> simp

/-- Two chain points in different columns are independent. -/
lemma diffcol (hP : P.Prime) (i i' : Fin m) {x0 : ℕ} (hx0 : x0 < P) {j j' : ℕ} (hjj : j < j')
    (hj' : j' ≤ t) :
    (P : ℝ) * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧ X P g i' j' τ = x0) ≤
      (tableSpace P m t).card := by
  obtain ⟨c, rfl⟩ : ∃ c, j' = c + 1 := ⟨j' - 1, by omega⟩
  have hc : c < t := by omega
  rw [cnt_hs P m t ⟨c, hc⟩]
  simp only [X_upd_succ, X_upd_le _ c hc _ i j (by omega)]
  calc _ ≤ ∑ τ ∈ tableSpace P m t, (if X P g i j τ = x0 then (P : ℝ) else 0) := by
        apply sum_le_sum; intro τ _
        by_cases h : X P g i j τ = x0
        · rw [if_pos h]
          calc _ ≤ cnt (range P ×ˢ range P) (fun ab => hstep P g ab (X P g i' c τ) = x0) :=
                cnt_mono _ _ _ (fun _ _ h' => h'.2)
            _ = P := by rw [cnt_eq_card]; exact_mod_cast card_hstep_eq hP g _ x0 hx0
        · rw [if_neg h]
          calc _ ≤ cnt (range P ×ˢ range P) (fun _ => False) :=
                cnt_mono _ _ _ (fun _ _ h' => h h'.1)
            _ = 0 := cnt_false _
    _ = P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0) := sum_ite_const _ _ _
    _ = (tableSpace P m t).card := XA hP i hx0 j (by omega)

/-- Two chains in the same column. -/
lemma samecol (hP : P.Prime) (hg : ∀ x < P, g x < P) {i i' : Fin m} (hii : i ≠ i') {x0 : ℕ}
    (hx0 : x0 < P) {j : ℕ} (hj : j < t) :
    (P : ℝ) * P * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧ X P g i' j τ = x0) ≤
      P * (tableSpace P m t).card + t * collCount P g * (tableSpace P m t).card := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hN : (0 : ℝ) ≤ (tableSpace P m t).card := Nat.cast_nonneg _
  have hcc : (0 : ℝ) ≤ collCount P g := Nat.cast_nonneg _
  rcases j with _ | c
  · have h1 := cnt_s P m t i (fun τ => X P g i 0 τ = x0 ∧ X P g i' 0 τ = x0)
    simp only [X_supd_self, X_supd_ne _ hii.symm, cp_zero] at h1
    have h2 : (P : ℝ) * cnt (tableSpace P m t) (fun τ => X P g i 0 τ = x0 ∧ X P g i' 0 τ = x0) ≤
        cnt (tableSpace P m t) (fun τ => X P g i' 0 τ = x0) := by
      rw [h1, cnt_eq_sum (tableSpace P m t)]
      apply sum_le_sum; intro τ _
      by_cases h : X P g i' 0 τ = x0
      · rw [if_pos h]
        calc _ ≤ cnt (range P) (fun u => u = x0) := cnt_mono _ _ _ (fun _ _ h' => h'.1)
          _ ≤ 1 := cnt_pt_le P x0
      · rw [if_neg h]
        calc _ ≤ cnt (range P) (fun _ => False) := cnt_mono _ _ _ (fun _ _ h' => h h'.2)
          _ = 0 := cnt_false _
    have h3 := XA (g := g) (t := t) hP i' hx0 0 (Nat.zero_le _)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ P * P)
    have h5 : (0 : ℝ) ≤ t * collCount P g * (tableSpace P m t).card := by positivity
    nlinarith
  · have hc : c < t := by omega
    have h1 : (P : ℝ) * P * cnt (tableSpace P m t)
        (fun τ => X P g i (c + 1) τ = x0 ∧ X P g i' (c + 1) τ = x0) ≤
        (tableSpace P m t).card +
          P * cnt (tableSpace P m t) (fun τ => g (X P g i c τ) = g (X P g i' c τ)) := by
      rw [cnt_hs P m t ⟨c, hc⟩]
      simp only [X_upd_succ]
      calc _ ≤ ∑ τ ∈ tableSpace P m t,
            (1 + if g (X P g i c τ) = g (X P g i' c τ) then (P : ℝ) else 0) := by
            apply sum_le_sum; intro τ hτ
            by_cases hgg : g (X P g i c τ) = g (X P g i' c τ)
            · rw [if_pos hgg]
              calc _ ≤ cnt (range P ×ˢ range P) (fun ab => hstep P g ab (X P g i c τ) = x0) :=
                    cnt_mono _ _ _ (fun _ _ h' => h'.1)
                _ = P := by rw [cnt_eq_card]; exact_mod_cast card_hstep_eq hP g _ x0 hx0
                _ ≤ 1 + P := by linarith
            · rw [if_neg hgg, add_zero, cnt_eq_card]
              exact_mod_cast card_pair_le_one hP g (hg _ (X_lt hP hτ i c)) (hg _ (X_lt hP hτ i' c))
                hgg x0 x0
        _ = _ := by rw [sum_add_distrib, sum_ite_const, sum_const, nsmul_eq_mul, mul_one]
    have hM := Mbound (t := t) hP hg hii c (by omega)
    have hct : ((c : ℝ) + 1) ≤ t := by exact_mod_cast hj.le
    have h6 : ((c : ℝ) + 1) * collCount P g * (tableSpace P m t).card ≤
        t * collCount P g * (tableSpace P m t).card := by
      apply mul_le_mul_of_nonneg_right _ hN
      exact mul_le_mul_of_nonneg_right hct hcc
    have h7 := mul_le_mul_of_nonneg_left h1 hPpos.le
    nlinarith

/-- First merge exactly at column `j+1`. -/
lemma lossJ (hP : P.Prime) (hg : ∀ x < P, g x < P) (i i' : Fin m) {x0 y : ℕ} (hx0 : x0 < P)
    (hgy : g x0 = y) {j : ℕ} (hj : j < t) :
    (P : ℝ) * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧ g (X P g i' j τ) ≠ y ∧
      X P g i (j + 1) τ = X P g i' (j + 1) τ) ≤ (tableSpace P m t).card := by
  rw [cnt_hs P m t ⟨j, hj⟩]
  simp only [X_upd_succ, X_upd_self]
  calc _ ≤ ∑ τ ∈ tableSpace P m t, (if X P g i j τ = x0 then (P : ℝ) else 0) := by
        apply sum_le_sum; intro τ hτ
        by_cases h : X P g i j τ = x0 ∧ g (X P g i' j τ) ≠ y
        · rw [if_pos h.1]
          have hne : g (X P g i j τ) ≠ g (X P g i' j τ) := fun e => h.2 (by rw [← e, h.1, hgy])
          calc _ ≤ cnt (range P ×ˢ range P)
                (fun ab => hstep P g ab (X P g i j τ) = hstep P g ab (X P g i' j τ)) :=
                cnt_mono _ _ _ (fun _ _ h' => h'.2.2)
            _ ≤ P := by
                rw [cnt_eq_card]
                exact_mod_cast card_coll_le hP g (hg _ (X_lt hP hτ i j)) (hg _ (X_lt hP hτ i' j)) hne
        · calc _ ≤ cnt (range P ×ˢ range P) (fun _ => False) :=
                cnt_mono _ _ _ (fun _ _ h' => h ⟨h'.1, h'.2.1⟩)
            _ = 0 := cnt_false _
            _ ≤ _ := by split_ifs <;> positivity
    _ = P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0) := sum_ite_const _ _ _
    _ = (tableSpace P m t).card := XA hP i hx0 j hj.le

/-- Distinct points with equal `g`-values in a later column. -/
lemma gcoll (hP : P.Prime) (hg : ∀ x < P, g x < P) (i i' : Fin m) {x0 : ℕ} {j c : ℕ} (hjc : j ≤ c)
    (hc : c < t) :
    (P : ℝ) * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧
      X P g i (c + 1) τ ≠ X P g i' (c + 1) τ ∧ g (X P g i (c + 1) τ) = g (X P g i' (c + 1) τ)) ≤
      collCount P g * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0) := by
  rw [cnt_hs P m t ⟨c, hc⟩]
  simp only [X_upd_succ, X_upd_le _ c hc _ i j hjc]
  calc _ ≤ ∑ τ ∈ tableSpace P m t, (if X P g i j τ = x0 then (collCount P g : ℝ) else 0) := by
        apply sum_le_sum; intro τ hτ
        by_cases h : X P g i j τ = x0
        · rw [if_pos h]
          by_cases hgg : g (X P g i c τ) = g (X P g i' c τ)
          · calc _ ≤ cnt (range P ×ˢ range P) (fun _ => False) :=
                  cnt_mono _ _ _ (fun _ _ h' => h'.2.1 (by unfold hstep; rw [hgg]))
              _ = 0 := cnt_false _
              _ ≤ _ := Nat.cast_nonneg _
          · calc _ ≤ cnt (range P ×ˢ range P)
                  (fun ab => g (hstep P g ab (X P g i c τ)) = g (hstep P g ab (X P g i' c τ))) :=
                  cnt_mono _ _ _ (fun _ _ h' => h'.2.2)
              _ ≤ _ := by
                  rw [cnt_eq_card]
                  exact_mod_cast card_gcoll_le hP g (hg _ (X_lt hP hτ i c)) (hg _ (X_lt hP hτ i' c))
                    hgg
        · rw [if_neg h]
          calc _ ≤ cnt (range P ×ˢ range P) (fun _ => False) :=
                cnt_mono _ _ _ (fun _ _ h' => h h'.1)
            _ = 0 := cnt_false _
    _ = _ := sum_ite_const _ _ _

/-- First merge at a column `c+1` with `j < c`. -/
lemma lossC (hP : P.Prime) (hg : ∀ x < P, g x < P) (i i' : Fin m) {x0 : ℕ} (hx0 : x0 < P)
    {j c : ℕ} (hjc : j < c) (hc : c < t) :
    (P : ℝ) * P * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧
      X P g i c τ ≠ X P g i' c τ ∧ X P g i (c + 1) τ = X P g i' (c + 1) τ) ≤
      P * (tableSpace P m t).card + collCount P g * (tableSpace P m t).card := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have h1 : (P : ℝ) * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧
      X P g i c τ ≠ X P g i' c τ ∧ X P g i (c + 1) τ = X P g i' (c + 1) τ) ≤
      P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0) +
      P * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧
        X P g i c τ ≠ X P g i' c τ ∧ g (X P g i c τ) = g (X P g i' c τ)) := by
    rw [cnt_hs P m t ⟨c, hc⟩]
    simp only [X_upd_succ, X_upd_self, X_upd_le _ c hc _ i j hjc.le]
    calc _ ≤ ∑ τ ∈ tableSpace P m t, ((if X P g i j τ = x0 then (P : ℝ) else 0) +
          (if X P g i j τ = x0 ∧ X P g i c τ ≠ X P g i' c τ ∧ g (X P g i c τ) = g (X P g i' c τ)
            then (P : ℝ) * P else 0)) := by
          apply sum_le_sum; intro τ hτ
          by_cases hA : X P g i j τ = x0 ∧ X P g i c τ ≠ X P g i' c τ
          · by_cases hgg : g (X P g i c τ) = g (X P g i' c τ)
            · rw [if_pos hA.1, if_pos ⟨hA.1, hA.2, hgg⟩]
              have := cnt_R_le P (fun ab => X P g i j τ = x0 ∧ X P g i c τ ≠ X P g i' c τ ∧
                hstep P g ab (X P g i c τ) = hstep P g ab (X P g i' c τ))
              linarith
            · rw [if_pos hA.1, if_neg (fun h => hgg h.2.2), add_zero]
              calc _ ≤ cnt (range P ×ˢ range P)
                    (fun ab => hstep P g ab (X P g i c τ) = hstep P g ab (X P g i' c τ)) :=
                    cnt_mono _ _ _ (fun _ _ h' => h'.2.2)
                _ ≤ P := by
                    rw [cnt_eq_card]
                    exact_mod_cast card_coll_le hP g (hg _ (X_lt hP hτ i c))
                      (hg _ (X_lt hP hτ i' c)) hgg
          · calc _ ≤ cnt (range P ×ˢ range P) (fun _ => False) :=
                  cnt_mono _ _ _ (fun _ _ h' => hA ⟨h'.1, h'.2.1⟩)
              _ = 0 := cnt_false _
              _ ≤ _ := by split_ifs <;> positivity
      _ = _ := by rw [sum_add_distrib, sum_ite_const, sum_ite_const]
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have h2 := gcoll (t := t) (x0 := x0) hP hg i i' (j := j) (c := c') (by omega) (by omega)
  have h3 := XA (g := g) (t := t) hP i hx0 j (by omega)
  have h4 := mul_le_mul_of_nonneg_left h1 hPpos.le
  nlinarith

/-- An occurrence at `(i, j)` is lost to chain `i'`. -/
lemma loss (hP : P.Prime) (hg : ∀ x < P, g x < P) (i i' : Fin m) {x0 y : ℕ} (hx0 : x0 < P)
    (hgy : g x0 = y) {j : ℕ} (hj : j < t) :
    (P : ℝ) * P * P * cnt (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧
      X P g i t τ = X P g i' t τ ∧ g (X P g i' j τ) ≠ y) ≤
      P * (tableSpace P m t).card +
        t * (P * (tableSpace P m t).card + collCount P g * (tableSpace P m t).card) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hcov := cnt_cover (tableSpace P m t) (fun τ => X P g i j τ = x0 ∧
      X P g i t τ = X P g i' t τ ∧ g (X P g i' j τ) ≠ y)
    (fun τ => X P g i j τ = x0 ∧ g (X P g i' j τ) ≠ y ∧ X P g i (j + 1) τ = X P g i' (j + 1) τ)
    (Ico (j + 1) t)
    (fun c τ => X P g i j τ = x0 ∧ X P g i c τ ≠ X P g i' c τ ∧
      X P g i (c + 1) τ = X P g i' (c + 1) τ)
    (by
      rintro τ _ ⟨h1, h2, h3⟩
      have hne : X P g i j τ ≠ X P g i' j τ := fun e => h3 (by rw [← e, h1, hgy])
      obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
        merge_exists (fun k => X P g i k τ) (fun k => X P g i' k τ) j t hj.le hne h2
      rcases eq_or_lt_of_le hc1 with rfl | hlt
      · exact Or.inl ⟨h1, h3, hc4⟩
      · exact Or.inr ⟨c, mem_Ico.mpr ⟨hlt, hc2⟩, h1, hc3, hc4⟩)
  have hJ := lossJ hP hg i i' hx0 hgy hj
  have hC : ∀ c ∈ Ico (j + 1) t, (P : ℝ) * P * P * cnt (tableSpace P m t) (fun τ =>
      X P g i j τ = x0 ∧ X P g i c τ ≠ X P g i' c τ ∧ X P g i (c + 1) τ = X P g i' (c + 1) τ) ≤
      P * (tableSpace P m t).card + collCount P g * (tableSpace P m t).card := fun c hc =>
    lossC hP hg i i' hx0 (by have := (mem_Ico.mp hc).1; omega) (mem_Ico.mp hc).2
  have hsum := sum_le_card_nsmul _ _ _ hC
  rw [nsmul_eq_mul, Nat.card_Ico, ← mul_sum] at hsum
  have hcard : (((t - (j + 1) : ℕ)) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
  have hB : 0 ≤ (P : ℝ) * (tableSpace P m t).card + collCount P g * (tableSpace P m t).card := by
    positivity
  have h1 := mul_le_mul_of_nonneg_left hcov (by positivity : (0 : ℝ) ≤ P * P * P)
  have h2 := mul_le_mul_of_nonneg_right hcard hB
  have h3 := mul_le_mul_of_nonneg_left hJ hPpos.le
  nlinarith

end table

/-- Bonferroni: `2 Σ_k |E_k| ≤ 2 |F| + Σ_{k ≠ l} |A_k ∩ A_l|` when `E_k ⊆ A_k ∩ F`. -/
lemma bonf {α κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset α) (E A : κ → α → Prop) (F : α → Prop)
    (hEA : ∀ k x, E k x → A k x) (hEF : ∀ k x, E k x → F x) :
    2 * ∑ k, cnt S (E k) ≤ 2 * cnt S F +
      ∑ kl ∈ (univ : Finset (κ × κ)).filter (fun kl => kl.1 ≠ kl.2),
        cnt S (fun x => A kl.1 x ∧ A kl.2 x) := by
  set D := (univ : Finset (κ × κ)).filter (fun kl => kl.1 ≠ kl.2) with hD
  have key : ∀ x ∈ S, 2 * ∑ k, (if E k x then (1 : ℝ) else 0) ≤
      2 * (if F x then (1 : ℝ) else 0) + ∑ kl ∈ D, (if A kl.1 x ∧ A kl.2 x then (1 : ℝ) else 0) := by
    intro x _
    set U := (univ : Finset κ).filter (fun k => E k x) with hU
    have hc : ∑ k, (if E k x then (1 : ℝ) else 0) = U.card := by rw [sum_boole]
    have hoff : (U.offDiag.card : ℝ) ≤
        ∑ kl ∈ D, (if A kl.1 x ∧ A kl.2 x then (1 : ℝ) else 0) := by
      rw [sum_boole]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro kl hkl
      rw [mem_offDiag] at hkl
      simp only [hU, mem_filter, mem_univ, true_and] at hkl
      simp only [hD, mem_filter, mem_univ, true_and]
      exact ⟨hkl.2.2, hEA _ _ hkl.1, hEA _ _ hkl.2.1⟩
    have hsnn : (0 : ℝ) ≤ ∑ kl ∈ D, (if A kl.1 x ∧ A kl.2 x then (1 : ℝ) else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    rw [hc]
    rcases Nat.eq_zero_or_pos U.card with h0 | hpos
    · rw [h0]
      have : (0 : ℝ) ≤ if F x then 1 else 0 := by split_ifs <;> norm_num
      push_cast; linarith
    · have hF : F x := by
        obtain ⟨k, hk⟩ := card_pos.mp hpos
        exact hEF k x (mem_filter.mp hk).2
      rw [if_pos hF]
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)] at hoff
      push_cast at hoff
      rcases Nat.lt_or_ge U.card 2 with h1 | h2
      · have : U.card = 1 := by omega
        rw [this] at hoff ⊢; push_cast at hoff ⊢; linarith
      · have h2' : (2 : ℝ) ≤ U.card := by exact_mod_cast h2
        nlinarith
  have e1 : ∑ k, cnt S (E k) = ∑ x ∈ S, ∑ k, (if E k x then (1 : ℝ) else 0) := by
    simp only [cnt_eq_sum]; exact sum_comm
  have e2 : ∑ kl ∈ D, cnt S (fun x => A kl.1 x ∧ A kl.2 x) =
      ∑ x ∈ S, ∑ kl ∈ D, (if A kl.1 x ∧ A kl.2 x then (1 : ℝ) else 0) := by
    simp only [cnt_eq_sum]; rw [Finset.sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun kl _ => by congr))
  rw [e1, e2, cnt_eq_sum S F, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum key

lemma sum_samecol (m t : ℕ) (C : ℝ) :
    ∑ kl : (Fin m × Fin t) × (Fin m × Fin t), (if kl.1.2 = kl.2.2 then C else 0) =
      (m * t) * (m * C) := by
  rw [Fintype.sum_prod_type]
  have : ∀ k : Fin m × Fin t, ∑ l : Fin m × Fin t, (if k.2 = l.2 then C else 0) = m * C := by
    intro k
    rw [Fintype.sum_prod_type]
    simp
  simp only [this, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

set_option maxHeartbeats 1000000 in
theorem main (P : ℕ) (hP : P.Prime) (g : ℕ → ℕ) (hg : ∀ x < P, g x < P) (m t y : ℕ)
    (hy : ∃ x < P, g x = y) (hQ : 32 * (m * t) * collCount P g ≤ P ^ 2) :
    (m * t : ℝ) / (8 * P) ≤ uprob (tableSpace P m t) (fun τ => Found P g τ.1 τ.2 y) := by
  obtain ⟨x0, hx0, hgy⟩ := hy
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hNpos : (0 : ℝ) < (tableSpace P m t).card := by
    have : ((fun _ => 0 : Fin m → ℕ), (fun _ => (0, 0) : Fin t → ℕ × ℕ)) ∈ tableSpace P m t := by
      unfold tableSpace; simp [hP.pos]
    exact_mod_cast card_pos.mpr ⟨_, this⟩
  have hup : uprob (tableSpace P m t) (fun τ => Found P g τ.1 τ.2 y) =
      cnt (tableSpace P m t) (fun τ => Found P g τ.1 τ.2 y) / (tableSpace P m t).card := rfl
  rw [hup]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Nat.cast_zero, zero_mul, zero_div]
    exact div_nonneg (cnt_nonneg _ _) hNpos.le
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    simp only [Nat.cast_zero, mul_zero, zero_div]
    exact div_nonneg (cnt_nonneg _ _) hNpos.le
  have hccP : (P : ℝ) ≤ collCount P g := by exact_mod_cast P_le_cc P g
  have hQ' : 32 * ((m : ℝ) * t) * collCount P g ≤ (P : ℝ) ^ 2 := by exact_mod_cast hQ
  set N : ℝ := ((tableSpace P m t).card : ℝ) with hN
  set cc : ℝ := (collCount P g : ℝ) with hcc
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  -- Bonferroni
  have hB := bonf (tableSpace P m t)
    (fun (k : Fin m × Fin t) τ => X P g k.1 k.2 τ = x0 ∧
      ¬ ∃ i', X P g i' t τ = X P g k.1 t τ ∧ g (X P g i' k.2 τ) ≠ y)
    (fun (k : Fin m × Fin t) τ => X P g k.1 k.2 τ = x0) (fun τ => Found P g τ.1 τ.2 y)
    (fun _ _ h => h.1)
    (fun k τ h => ⟨k.2, k.1, by show g (X P g k.1 k.2 τ) = y; rw [h.1, hgy],
      fun i' hend => by
        by_contra hne
        exact h.2 ⟨i', hend, hne⟩⟩)
  -- each E_k
  have hE : ∀ k : Fin m × Fin t, (P : ℝ) * P * N - m * (P * N + t * (P * N + cc * N)) ≤
      (P : ℝ) * P * P * cnt (tableSpace P m t) (fun τ => X P g k.1 k.2 τ = x0 ∧
        ¬ ∃ i', X P g i' t τ = X P g k.1 t τ ∧ g (X P g i' k.2 τ) ≠ y) := by
    intro k
    have hA := XA (g := g) (t := t) hP k.1 hx0 k.2 k.2.isLt.le
    have hsp := cnt_split (tableSpace P m t) (fun τ => X P g k.1 k.2 τ = x0)
      (fun τ => ∃ i', X P g i' t τ = X P g k.1 t τ ∧ g (X P g i' k.2 τ) ≠ y)
    have hcov := cnt_cover (tableSpace P m t)
      (fun τ => X P g k.1 k.2 τ = x0 ∧ ∃ i', X P g i' t τ = X P g k.1 t τ ∧ g (X P g i' k.2 τ) ≠ y)
      (fun _ => False) (univ : Finset (Fin m))
      (fun i' τ => X P g k.1 k.2 τ = x0 ∧ X P g k.1 t τ = X P g i' t τ ∧ g (X P g i' k.2 τ) ≠ y)
      (by
        rintro τ _ ⟨h1, i', h2, h3⟩
        exact Or.inr ⟨i', mem_univ _, h1, h2.symm, h3⟩)
    rw [cnt_false, zero_add] at hcov
    have hL : ∀ i' ∈ (univ : Finset (Fin m)), (P : ℝ) * P * P * cnt (tableSpace P m t) (fun τ =>
        X P g k.1 k.2 τ = x0 ∧ X P g k.1 t τ = X P g i' t τ ∧ g (X P g i' k.2 τ) ≠ y) ≤
        P * N + t * (P * N + cc * N) := fun i' _ => loss hP hg k.1 i' hx0 hgy k.2.isLt
    have hLs := sum_le_card_nsmul _ _ _ hL
    rw [nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_sum] at hLs
    have h1 := mul_le_mul_of_nonneg_left hcov (by positivity : (0 : ℝ) ≤ P * P * P)
    have h2 := mul_le_mul_of_nonneg_left hsp (by positivity : (0 : ℝ) ≤ P * P * P)
    have h3 : (P : ℝ) * P * (P * cnt (tableSpace P m t) (fun τ => X P g k.1 k.2 τ = x0)) =
        P * P * N := by rw [hA]
    nlinarith
  have hEs := card_nsmul_le_sum _ _ _ (fun k (_ : k ∈ (univ : Finset (Fin m × Fin t))) => hE k)
  rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← mul_sum] at hEs
  -- pairs
  have hpair : ∀ kl ∈ (univ : Finset ((Fin m × Fin t) × (Fin m × Fin t))).filter
      (fun kl => kl.1 ≠ kl.2), (P : ℝ) * P * P * cnt (tableSpace P m t)
        (fun τ => X P g kl.1.1 kl.1.2 τ = x0 ∧ X P g kl.2.1 kl.2.2 τ = x0) ≤
        P * N + (if kl.1.2 = kl.2.2 then t * cc * N else 0) := by
    intro kl hkl
    simp only [mem_filter, mem_univ, true_and] at hkl
    by_cases hc : kl.1.2 = kl.2.2
    · rw [if_pos hc]
      have hii : kl.1.1 ≠ kl.2.1 := fun h => hkl (Prod.ext h hc)
      have hv : ((kl.2.2 : ℕ)) = kl.1.2 := by rw [hc]
      rw [hv]
      exact samecol hP hg hii hx0 kl.1.2.isLt
    · rw [if_neg hc, add_zero]
      have hv : (kl.1.2 : ℕ) ≠ kl.2.2 := fun h => hc (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hv with hlt | hlt
      · have := diffcol (g := g) hP kl.1.1 kl.2.1 hx0 hlt kl.2.2.isLt.le
        nlinarith
      · have := diffcol (g := g) hP kl.2.1 kl.1.1 hx0 hlt kl.1.2.isLt.le
        rw [cnt_congr _ _ _ (fun x _ => and_comm)] at this
        nlinarith
  have hps := sum_le_sum hpair
  have hps2 : ∑ kl ∈ (univ : Finset ((Fin m × Fin t) × (Fin m × Fin t))).filter
      (fun kl => kl.1 ≠ kl.2), ((P : ℝ) * N + (if kl.1.2 = kl.2.2 then t * cc * N else 0)) ≤
      ∑ kl : (Fin m × Fin t) × (Fin m × Fin t),
        ((P : ℝ) * N + (if kl.1.2 = kl.2.2 then t * cc * N else 0)) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro kl _ _
    have : (0 : ℝ) ≤ if kl.1.2 = kl.2.2 then t * cc * N else 0 := by
      split_ifs <;> positivity
    positivity
  have hU : ∑ kl : (Fin m × Fin t) × (Fin m × Fin t),
      ((P : ℝ) * N + (if kl.1.2 = kl.2.2 then t * cc * N else 0)) =
      (m * t) * (m * t) * (P * N) + (m * t) * (m * (t * cc * N)) := by
    rw [sum_add_distrib, sum_samecol, sum_const, card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hU] at hps2
  rw [← mul_sum] at hps
  -- arithmetic
  set a := cnt (tableSpace P m t) (fun τ => Found P g τ.1 τ.2 y) with ha
  set sE := ∑ k : Fin m × Fin t, cnt (tableSpace P m t) (fun τ => X P g k.1 k.2 τ = x0 ∧
      ¬ ∃ i', X P g i' t τ = X P g k.1 t τ ∧ g (X P g i' k.2 τ) ≠ y) with hsE
  set SD := ∑ kl ∈ (univ : Finset ((Fin m × Fin t) × (Fin m × Fin t))).filter
      (fun kl => kl.1 ≠ kl.2), cnt (tableSpace P m t)
        (fun τ => X P g kl.1.1 kl.1.2 τ = x0 ∧ X P g kl.2.1 kl.2.2 τ = x0) with hSD
  have hmtP : (m : ℝ) * t * P ≤ m * t * cc := by
    apply mul_le_mul_of_nonneg_left hccP; positivity
  have hmP : (m : ℝ) * P ≤ m * t * P := by
    have := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ m * P)
    linarith
  have hkey : 0 ≤ 7 * (P : ℝ) ^ 2 - 8 * m * P - 12 * m * t * P - 12 * m * t * cc := by
    nlinarith [sq_nonneg (P : ℝ)]
  have hW : (0 : ℝ) ≤ m * t * N := by positivity
  have hprod := mul_nonneg hW hkey
  have hB2 : 2 * sE ≤ 2 * a + SD := hB
  have hB'' := mul_le_mul_of_nonneg_left hB2 (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ 3)
  push_cast at hEs
  have hfin : (m : ℝ) * t * N * P ^ 2 ≤ 8 * (P ^ 3 * a) := by
    linarith [hB'', hEs, hps, hps2, hprod]
  rw [div_le_div_iff₀ (by positivity) hNpos]
  have hP2 : (0 : ℝ) < P ^ 2 := by positivity
  have h' : (P : ℝ) ^ 2 * (m * t * N) ≤ P ^ 2 * (a * (8 * P)) := by linarith [hfin]
  exact le_of_mul_le_mul_left h' hP2

end RS3_V2

open RecoveryStorage3SUM.Rainbow in
theorem solution (P : ℕ) (hP : P.Prime) (g : ℕ → ℕ) (hg : ∀ x < P, g x < P) (m t y : ℕ)
    (hy : ∃ x < P, g x = y) (hmt : m * t ≤ P) (hQ : 32 * (m * t) * collCount P g ≤ P ^ 2) :
    (m * t : ℝ) / (8 * P) ≤ uprob (tableSpace P m t) (fun τ => Found P g τ.1 τ.2 y) :=
  RS3_V2.main P hP g hg m t y hy hQ
