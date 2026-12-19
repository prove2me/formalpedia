-- Prove2me | solution 1 for MixedPB.mes_style_support_order_violates_arbitrarily_weak_alpha_ejr_after_any_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:17:02.592478+00:00
-- url     : https://prove2.me/submissions/5dd9bd35-2b76-44e6-82de-854a39ed20ff

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_10.hex_9a.Def_MixedPB_MESStyleSupportOrder
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.MSWeakAlpha

open MixedPB

abbrev V (g : ℕ) := Fin (4 * g + 6)
abbrev Pj (g k : ℕ) [NeZero g] := Option (Fin g ⊕ Fin (k + 1))

def vG {g : ℕ} (j : Fin g) : V g := ⟨j.val, by omega⟩

def zv (g : ℕ) : V g := ⟨2 * g + 3, by omega⟩

def suppF (g : ℕ) : Finset (V g) :=
  Finset.univ.filter fun i => g ≤ i.val ∧ i.val < 2 * g + 3

def suppD (g : ℕ) : Finset (V g) :=
  Finset.univ.filter fun i => g ≤ i.val ∧ i.val < 2 * g + 1

theorem suppD_sub {g : ℕ} : suppD g ⊆ suppF g := by
  intro i hi; simp only [suppD, suppF, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

def suppG (g : ℕ) : Finset (V g) := Finset.univ.filter fun i => i.val < g

def supp {g k : ℕ} [NeZero g] : Pj g k → Finset (V g)
  | none => suppF g
  | some (Sum.inl j) => insert (vG j) (suppD g)
  | some (Sum.inr _) => suppG g

def cst {g k : ℕ} [NeZero g] : Pj g k → ℝ
  | none => (g : ℝ) + 3
  | some _ => 1

theorem cst_pos {g k : ℕ} [NeZero g] (p : Pj g k) : 0 < cst p := by
  rcases p with _ | _ <;> simp only [cst] <;> positivity

theorem card_filter_fin (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin N => p i.val).card = ((Finset.range N).filter p).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨hm, hp⟩; exact ⟨⟨m, hm⟩, hp, rfl⟩

theorem card_suppF (g : ℕ) : (suppF g).card = g + 3 := by
  unfold suppF
  rw [card_filter_fin (4 * g + 6) (fun m => g ≤ m ∧ m < 2 * g + 3)]
  have : (Finset.range (4 * g + 6)).filter (fun m => g ≤ m ∧ m < 2 * g + 3) = Finset.Ico g (2 * g + 3) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem card_suppD (g : ℕ) : (suppD g).card = g + 1 := by
  unfold suppD
  rw [card_filter_fin (4 * g + 6) (fun m => g ≤ m ∧ m < 2 * g + 1)]
  have : (Finset.range (4 * g + 6)).filter (fun m => g ≤ m ∧ m < 2 * g + 1) = Finset.Ico g (2 * g + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem card_suppG (g : ℕ) : (suppG g).card = g := by
  unfold suppG
  rw [card_filter_fin (4 * g + 6) (fun m => m < g)]
  have : (Finset.range (4 * g + 6)).filter (fun m => m < g) = Finset.range g := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

noncomputable def inst (g k : ℕ) [NeZero g] : Instance (4 * g + 6) (Pj g k) where
  budget := 4 * (g : ℝ) + 6
  approvals := fun i => Finset.univ.filter fun p => i ∈ supp p
  cost := cst
  n_pos := by omega
  budget_pos := by positivity
  cost_pos := cst_pos
  support_nonempty := by
    intro p
    have h : (Finset.univ.filter fun i => p ∈ (Finset.univ.filter fun q => i ∈ supp q)) = supp p := by
      ext i; simp
    rw [h, ← Finset.card_pos]
    have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
    rcases p with _ | j | t
    · simp only [supp]; rw [card_suppF]; omega
    · simp only [supp]; exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
    · simp only [supp]; rw [card_suppG]; exact hg

theorem budget_eq (g k : ℕ) [NeZero g] : (inst g k).budget = 4 * (g : ℝ) + 6 := rfl
theorem cost_none (g k : ℕ) [NeZero g] : (inst g k).cost none = (g : ℝ) + 3 := rfl
theorem cost_some {g k : ℕ} [NeZero g] (x : Fin g ⊕ Fin (k + 1)) : (inst g k).cost (some x) = 1 := rfl

theorem supporters_eq {g k : ℕ} [NeZero g] (p : Pj g k) : supporters (inst g k) p = supp p := by
  ext i; simp [supporters, inst]

theorem mem_appr {g k : ℕ} [NeZero g] (i : V g) (p : Pj g k) : p ∈ (inst g k).approvals i ↔ i ∈ supp p := by
  simp [inst]

def rEmb (g k : ℕ) [NeZero g] : Fin g ↪ Pj g k := ⟨fun j => some (Sum.inl j), by intro a b h; simpa using h⟩
def qEmb (g k : ℕ) [NeZero g] : Fin (k + 1) ↪ Pj g k := ⟨fun t => some (Sum.inr t), by intro a b h; simpa using h⟩
def qEmb' (g k : ℕ) [NeZero g] : Fin k ↪ Pj g k :=
  ⟨fun t => some (Sum.inr (Fin.castSucc t)), by intro a b h; simpa using h⟩

def pre (g k : ℕ) [NeZero g] : Finset (Pj g k) := insert none (Finset.univ.map (rEmb g k))

theorem mem_pre {g k : ℕ} [NeZero g] (x : Pj g k) : x ∈ pre g k ↔ ∀ t, x ≠ some (Sum.inr t) := by
  rcases x with _ | j | t
  · exact ⟨fun _ t h => (by cases h), fun _ => Finset.mem_insert_self _ _⟩
  · exact ⟨fun _ t h => (by cases h),
      fun _ => Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ j))⟩
  · constructor
    · intro h; exfalso
      rw [pre, Finset.mem_insert] at h
      rcases h with h | h
      · cases h
      · rw [Finset.mem_map] at h
        obtain ⟨a, -, ha⟩ := h
        change some (Sum.inl a) = some (Sum.inr t) at ha
        cases ha
    · intro h; exact absurd rfl (h t)

theorem none_notMem_map {g k : ℕ} [NeZero g] (A : Finset (Fin g)) : (none : Pj g k) ∉ A.map (rEmb g k) := by
  simp [rEmb]

theorem costSet_map_r {g k : ℕ} [NeZero g] (A : Finset (Fin g)) :
    costSet (inst g k) (A.map (rEmb g k)) = A.card := by
  rw [costSet, Finset.sum_map, Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro x _; rw [Nat.cast_one]; rfl

theorem costSet_pre (g k : ℕ) [NeZero g] : costSet (inst g k) (pre g k) = 2 * (g : ℝ) + 3 := by
  rw [pre, costSet, Finset.sum_insert (none_notMem_map _), ← costSet, costSet_map_r]
  simp [budget_eq, cost_none, cost_some]; ring

theorem vG_notMem_suppF {g : ℕ} (j : Fin g) : vG j ∉ suppF g := by
  simp [suppF, vG]

theorem vG_notMem_suppD {g : ℕ} (j : Fin g) : vG j ∉ suppD g := fun h => vG_notMem_suppF j (suppD_sub h)

theorem vG_inj {g : ℕ} {a b : Fin g} (h : vG a = vG b) : a = b := by
  simp only [vG, Fin.mk.injEq] at h; exact Fin.ext h

theorem card_supp_le {g k : ℕ} [NeZero g] (p : Pj g k) : (supp p).card ≤ g + 3 := by
  rcases p with _ | j | t
  · simp only [supp]; rw [card_suppF]
  · simp only [supp]; rw [Finset.card_insert_of_notMem (vG_notMem_suppD j), card_suppD]; omega
  · simp only [supp]; rw [card_suppG]; omega

theorem card_supp_le_none {g k : ℕ} [NeZero g] : (supp (none : Pj g k)).card = g + 3 := by
  simp only [supp]; rw [card_suppF]

theorem card_supp_r {g k : ℕ} [NeZero g] (j : Fin g) : (supp (some (Sum.inl j) : Pj g k)).card = g + 2 := by
  simp only [supp]; rw [Finset.card_insert_of_notMem (vG_notMem_suppD j), card_suppD]

/-! ### Greedy -/

theorem greedy_step {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (v : GreedyVariant) (B_G : ℝ) (S T : Finset P) (p : P)
    (hp : p ∉ S) (haff : costSet I S + I.cost p ≤ B_G)
    (hmax : ∀ q, q ∉ S → (supporters I q).card ≤ (supporters I p).card)
    (hrest : GreedyRun I B_G v (insert p S) T) : GreedyRun I B_G v S T := by
  cases v with
  | standard => exact GreedyRun.step_standard S T p rfl ⟨⟨hp, haff⟩, fun q hq => hmax q hq.1⟩ hrest
  | earlyStopping => exact GreedyRun.step_early S T p rfl ⟨hp, hmax⟩ haff hrest

theorem greedy_aux (g k : ℕ) [NeZero g] (v : GreedyVariant) : ∀ r : ℕ, ∀ A : Finset (Fin g),
    (Finset.univ \ A).card = r →
    GreedyRun (inst g k) (2 * (g : ℝ) + 3) v (insert none (A.map (rEmb g k))) (pre g k) := by
  intro r
  induction r with
  | zero =>
    intro A hA
    have hAu : A = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hA
      exact Finset.eq_univ_of_forall fun j => hA (Finset.mem_univ j)
    subst hAu
    apply GreedyRun.stop
    intro x hx
    have h1 : insert none ((Finset.univ : Finset (Fin g)).map (rEmb g k)) = pre g k := rfl
    rw [h1, costSet_pre]
    have := (inst g k).cost_pos x
    linarith
  | succ r ih =>
    intro A hA
    obtain ⟨j, hj⟩ : (Finset.univ \ A).Nonempty := by rw [← Finset.card_pos]; omega
    have hjA : j ∉ A := by simpa using hj
    have hcardA : A.card + 1 ≤ g := by
      have h1 : A.card < (Finset.univ : Finset (Fin g)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
          fun h => hjA (h ▸ Finset.mem_univ j)⟩)
      simp at h1; omega
    have hcardR : (A.card : ℝ) + 1 ≤ g := by exact_mod_cast hcardA
    refine greedy_step _ v _ _ _ (some (Sum.inl j)) ?_ ?_ ?_ ?_
    · show rEmb g k j ∉ insert none (A.map (rEmb g k))
      rw [Finset.mem_insert, Finset.mem_map', not_or]
      exact ⟨by simp [rEmb], hjA⟩
    · rw [costSet, Finset.sum_insert (none_notMem_map _), ← costSet, costSet_map_r]
      simp only [cost_none, cost_some]; linarith
    · intro q hq
      rw [supporters_eq, supporters_eq, card_supp_r]
      rcases q with _ | j' | t
      · exact absurd (Finset.mem_insert_self _ _) hq
      · rw [card_supp_r]
      · simp only [supp]; rw [card_suppG]; omega
    · have hnew : insert (some (Sum.inl j) : Pj g k) (insert none (A.map (rEmb g k))) =
          insert none ((insert j A).map (rEmb g k)) := by
        rw [Finset.map_insert, Finset.insert_comm]; rfl
      rw [hnew]
      apply ih
      have : Finset.univ \ insert j A = (Finset.univ \ A).erase j := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hj, hA]; rfl

theorem greedy (g k : ℕ) [NeZero g] (v : GreedyVariant) :
    IsGreedyOutcome (inst g k) v (2 * (g : ℝ) + 3) ∅ (pre g k) := by
  refine greedy_step _ v _ _ _ none (Finset.notMem_empty _) ?_ ?_ ?_
  · simp only [costSet, Finset.sum_empty, cost_none]; linarith
  · intro q _
    rw [supporters_eq, supporters_eq, card_supp_le_none]; exact card_supp_le q
  · have := greedy_aux g k v _ ∅ rfl
    simpa using this

/-! ### MES-Style payments (order: `F` first, then the `r_j`) -/

open Classical in
noncomputable def rem {g : ℕ} (A : Finset (Fin g)) (i : V g) : ℝ :=
  if i ∈ suppF g ∨ ∃ j ∈ A, vG j = i then 0 else 1

theorem rem_le_one {g : ℕ} (A : Finset (Fin g)) (i : V g) : rem A i ≤ 1 := by
  unfold rem; split_ifs <;> norm_num

theorem rem_nonneg {g : ℕ} (A : Finset (Fin g)) (i : V g) : 0 ≤ rem A i := by
  unfold rem; split_ifs <;> norm_num

noncomputable def st {g : ℕ} (k : ℕ) [NeZero g] (A : Finset (Fin g)) : MESStyleState (4 * g + 6) (Pj g k) :=
  ⟨insert none (A.map (rEmb g k)), rem A, fun i => 1 - rem A i⟩

theorem style_first (g k : ℕ) [NeZero g] :
    MESStyleStep (inst g k) none (mesStyleStart (inst g k).budget) (st k ∅) := by
  have hb : (inst g k).budget / ((4 * g + 6 : ℕ) : ℝ) = 1 := by
    rw [budget_eq]; push_cast; field_simp
  have hcF : ((suppF g).card : ℝ) = (g : ℝ) + 3 := by rw [card_suppF]; push_cast; ring
  have hρ : (1 : ℝ) / ((g : ℝ) + 3) * (inst g k).cost none = 1 := by rw [cost_none]; field_simp
  refine ⟨by simp [mesStyleStart], by simp [st, mesStyleStart], Or.inl ⟨?_, 1 / ((g : ℝ) + 3), ⟨by positivity, ?_⟩, ?_, ?_⟩⟩
  · simp only [mesStyleStart, hb, supporters_eq, supp, Finset.sum_const, nsmul_eq_mul, mul_one, hcF,
      cost_none, le_refl]
  · simp only [mesStyleStart, hb, supporters_eq, supp, cost_none]
    have h1 : (1 : ℝ) / ((g : ℝ) + 3) * ((g : ℝ) + 3) = 1 := by field_simp
    rw [h1, min_self, Finset.sum_const, nsmul_eq_mul, mul_one, hcF]
  · funext i
    have h1 : (1 : ℝ) / ((g : ℝ) + 3) * ((g : ℝ) + 3) = 1 := by field_simp
    simp only [st, mesStyleStart, hb, supporters_eq, supp, cost_none, h1, min_self, rem]
    by_cases hi : i ∈ suppF g <;> simp [hi]
  · funext i
    have h1 : (1 : ℝ) / ((g : ℝ) + 3) * ((g : ℝ) + 3) = 1 := by field_simp
    simp only [st, mesStyleStart, hb, supporters_eq, supp, cost_none, h1, min_self, rem]
    by_cases hi : i ∈ suppF g <;> simp [hi]

theorem style_step (g k : ℕ) [NeZero g] (A : Finset (Fin g)) (j : Fin g) (hjA : j ∉ A) :
    MESStyleStep (inst g k) (some (Sum.inl j)) (st k A) (st k (insert j A)) := by
  have hremj : rem A (vG j) = 1 := by
    unfold rem
    rw [if_neg]
    rintro (h | ⟨j', hj', h⟩)
    · exact vG_notMem_suppF j h
    · exact hjA (vG_inj h ▸ hj')
  have hremF : ∀ i ∈ suppD g, rem A i = 0 := fun i hi => by
    unfold rem; rw [if_pos (Or.inl (suppD_sub hi))]
  have hsum : ∑ i ∈ insert (vG j) (suppD g), rem A i = 1 := by
    rw [Finset.sum_insert (vG_notMem_suppD j), hremj, Finset.sum_eq_zero hremF]; ring
  have hmin : ∀ i, min (rem A i) (1 * 1) = rem A i := fun i => by
    rw [mul_one]; exact min_eq_left (rem_le_one A i)
  refine ⟨?_, ?_, Or.inl ⟨?_, 1, ⟨by norm_num, ?_⟩, ?_, ?_⟩⟩
  · show rEmb g k j ∉ insert none (A.map (rEmb g k))
    rw [Finset.mem_insert, Finset.mem_map', not_or]
    exact ⟨by simp [rEmb], hjA⟩
  · simp only [st]; rw [Finset.map_insert, Finset.insert_comm]; rfl
  · simp only [st, supporters_eq, supp, hsum, budget_eq, cost_none, cost_some, le_refl]
  · simp only [st, supporters_eq, supp, budget_eq, cost_none, cost_some]
    rw [Finset.sum_congr rfl (fun i _ => hmin i), hsum]
  · funext i
    simp only [st, supporters_eq, supp, budget_eq, cost_none, cost_some, hmin, sub_self]
    unfold rem
    by_cases hi : i ∈ insert (vG j) (suppD g)
    · rw [if_pos hi, if_pos]
      rcases Finset.mem_insert.1 hi with h | h
      · exact Or.inr ⟨j, Finset.mem_insert_self _ _, h.symm⟩
      · exact Or.inl (suppD_sub h)
    · rw [if_neg hi]
      rw [Finset.mem_insert, not_or] at hi
      congr 1
      apply propext
      constructor
      · rintro (h | ⟨j', hj', h⟩)
        · exact Or.inl h
        · rcases Finset.mem_insert.1 hj' with rfl | hj'
          · exact absurd h.symm hi.1
          · exact Or.inr ⟨j', hj', h⟩
      · rintro (h | ⟨j', hj', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j', Finset.mem_insert_of_mem hj', h⟩
  · funext i
    simp only [st, supporters_eq, supp, budget_eq, cost_none, cost_some, hmin]
    have key : rem (insert j A) i = if i ∈ insert (vG j) (suppD g) then 0 else rem A i := by
      unfold rem
      by_cases hi : i ∈ insert (vG j) (suppD g)
      · rw [if_pos hi, if_pos]
        rcases Finset.mem_insert.1 hi with h | h
        · exact Or.inr ⟨j, Finset.mem_insert_self _ _, h.symm⟩
        · exact Or.inl (suppD_sub h)
      · rw [if_neg hi]
        rw [Finset.mem_insert, not_or] at hi
        congr 1
        apply propext
        constructor
        · rintro (h | ⟨j', hj', h⟩)
          · exact Or.inl h
          · rcases Finset.mem_insert.1 hj' with rfl | hj'
            · exact absurd h.symm hi.1
            · exact Or.inr ⟨j', hj', h⟩
        · rintro (h | ⟨j', hj', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j', Finset.mem_insert_of_mem hj', h⟩
    rw [key]
    split_ifs <;> ring

theorem style_aux (g k : ℕ) [NeZero g] : ∀ r : ℕ, ∀ A : Finset (Fin g), (Finset.univ \ A).card = r →
    MESStyleSupportRun (inst g k) (pre g k) (st k A) (st k Finset.univ) := by
  intro r
  induction r with
  | zero =>
    intro A hA
    have hAu : A = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hA
      exact Finset.eq_univ_of_forall fun j => hA (Finset.mem_univ j)
    subst hAu
    exact MESStyleSupportRun.refl _
  | succ r ih =>
    intro A hA
    obtain ⟨j, hj⟩ : (Finset.univ \ A).Nonempty := by rw [← Finset.card_pos]; omega
    have hjA : j ∉ A := by simpa using hj
    refine MESStyleSupportRun.step _ (st k (insert j A)) _ _ ((mem_pre _).2 (fun t h => by cases h)) ?_
      (style_step g k A j hjA) (ih _ ?_)
    · intro q hq hq'
      rw [supporters_eq, supporters_eq, card_supp_r]
      rcases q with _ | j' | t
      · exact absurd (Finset.mem_insert_self _ _) hq'
      · rw [card_supp_r]
      · exact absurd rfl ((mem_pre _).1 hq t)
    have : Finset.univ \ insert j A = (Finset.univ \ A).erase j := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [this, Finset.card_erase_of_mem hj, hA]; rfl

theorem rem_univ {g : ℕ} (i : V g) :
    rem (Finset.univ : Finset (Fin g)) i = if 2 * g + 3 ≤ i.val then 1 else 0 := by
  unfold rem
  by_cases hz : 2 * g + 3 ≤ i.val
  · rw [if_neg, if_pos hz]
    rintro (h | ⟨j, -, h⟩)
    · simp [suppF] at h; omega
    · have := congrArg Fin.val h; simp [vG] at this; have h2 := j.isLt; omega
  · rw [if_pos, if_neg hz]
    by_cases hg : i.val < g
    · exact Or.inr ⟨⟨i.val, hg⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · left; simp [suppF]; omega

noncomputable def πv (g : ℕ) (i : V g) : ℝ := 1 - rem (Finset.univ : Finset (Fin g)) i
noncomputable def bv (g : ℕ) (i : V g) : ℝ := if 2 * g + 3 ≤ i.val then 1 else 0

theorem style (g k : ℕ) [NeZero g] :
    IsMESStyleSupportOrderPayment (inst g k) (inst g k).budget (pre g k) (πv g) := by
  refine ⟨st k Finset.univ, MESStyleSupportRun.step _ (st k ∅) _ none (Finset.mem_insert_self _ _)
    (fun q _ _ => by rw [supporters_eq, supporters_eq, card_supp_le_none]; exact card_supp_le q)
    (style_first g k) (style_aux g k _ ∅ rfl), rfl, rfl⟩

theorem endow (g : ℕ) (i : V g) : πv g i + bv g i = 1 := by
  simp only [πv, bv, rem_univ]; split_ifs <;> ring

theorem sum_ind (g : ℕ) :
    ∑ i : V g, (if 2 * g + 3 ≤ i.val then (1 : ℝ) else 0) = 2 * (g : ℝ) + 3 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_filter_fin (4 * g + 6) (fun m => 2 * g + 3 ≤ m)]
  have : (Finset.range (4 * g + 6)).filter (fun m => 2 * g + 3 ≤ m) = Finset.Ico (2 * g + 3) (4 * g + 6) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico, show 4 * g + 6 - (2 * g + 3) = 2 * g + 3 by omega]; push_cast; ring

theorem sum_pi (g : ℕ) : ∑ i : V g, πv g i = 2 * (g : ℝ) + 3 := by
  simp only [πv, rem_univ, Finset.sum_sub_distrib, sum_ind, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

theorem profile (g k : ℕ) [NeZero g] :
    IsPreallocationProfile (inst g k) (pre g k) (1 / 2) (πv g) (bv g) := by
  have hpos : (0 : ℝ) < 4 * (g : ℝ) + 6 := by positivity
  refine ⟨by positivity, ⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, 1, ⟨fun i => ?_, zv g, ?_⟩, ?_⟩
  · simp only [πv, rem_univ]; split_ifs <;> norm_num
  · rw [sum_pi, costSet_pre]
  · simp only [bv]; split_ifs <;> norm_num
  · simp only [bv, sum_ind, budget_eq]; ring
  · rw [endow]
  · rw [endow]
  · intro b' L' hb' hL'
    have h1 : ∑ i : V g, L' ≤ ∑ i : V g, (πv g i + b' i) := Finset.sum_le_sum fun i _ => hL'.1 i
    rw [Finset.sum_add_distrib, sum_pi, hb'.2] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, budget_eq] at h1
    push_cast at h1
    nlinarith

theorem mes (g k : ℕ) [NeZero g] : IsCostMESOutcome (inst g k) (pre g k) (bv g) (pre g k) := by
  refine ⟨⟨pre g k, bv g⟩, MESRun.refl _, ?_, rfl⟩
  intro p hp
  rcases p with _ | j | t
  · exact absurd (Finset.mem_insert_self _ _) hp
  · exact absurd ((mem_pre _).2 (fun t h => by cases h)) hp
  · simp only [SupporterFunds, supporters_eq, supp, bv, budget_eq, cost_none, cost_some]
    rw [Finset.sum_eq_zero]
    · norm_num
    · intro i hi
      rw [if_neg]
      simp [suppG] at hi; omega

/-! ### The violated group -/

theorem none_notMem_appr {g k : ℕ} [NeZero g] (i : V g) (hi : i.val < g) :
    (none : Pj g k) ∉ (inst g k).approvals i := by
  rw [mem_appr]; simp [supp, suppF]; omega

theorem costSet_of_sub {g k : ℕ} [NeZero g] (i : V g) (hi : i.val < g) (S : Finset (Pj g k))
    (hS : S ⊆ (inst g k).approvals i) : costSet (inst g k) S = S.card := by
  rw [costSet, Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rcases x with _ | _
  · exact absurd (hS hx) (none_notMem_appr i hi)
  · simp [budget_eq, cost_none, cost_some]

theorem sat_le {g k : ℕ} [NeZero g] (i : V g) (hi : i.val < g) :
    costSatisfaction (inst g k) i (pre g k) ≤ 1 := by
  rw [costSatisfaction, costSet_of_sub i hi _ Finset.inter_subset_right]
  have : (pre g k ∩ (inst g k).approvals i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_inter, mem_appr] at ha hb
    rcases a with _ | ja | ta
    · simp [supp, suppF] at ha; omega
    · rcases b with _ | jb | tb
      · simp [supp, suppF] at hb; omega
      · have h1 : i = vG ja := by
          rcases Finset.mem_insert.1 ha.2 with h | h
          · exact h
          · simp [suppD] at h; omega
        have h2 : i = vG jb := by
          rcases Finset.mem_insert.1 hb.2 with h | h
          · exact h
          · simp [suppD] at h; omega
        rw [vG_inj (h1.symm.trans h2)]
      · exact absurd rfl ((mem_pre _).1 hb.1 tb)
    · exact absurd rfl ((mem_pre _).1 ha.1 ta)
  exact_mod_cast this

theorem G_nonempty {g : ℕ} (hg : 1 ≤ g) : (suppG g).Nonempty :=
  ⟨⟨0, by omega⟩, by simp [suppG]; omega⟩

theorem q_common {g k : ℕ} [NeZero g] (t : Pj g k) (ht : ∃ s, t = some (Sum.inr s)) :
    t ∈ commonApproved (inst g k) (suppG g) := by
  obtain ⟨s, rfl⟩ := ht
  simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hi; rw [mem_appr]; exact hi

theorem q_notMem_pre {g k : ℕ} [NeZero g] (s : Fin (k + 1)) : (some (Sum.inr s) : Pj g k) ∉ pre g k :=
  fun h => (mem_pre _).1 h s rfl

theorem violation (g k : ℕ) [NeZero g] (hg : 1 ≤ g) (θ : ℝ) (hθg : (k : ℝ) + 1 ≤ θ * g / 2) :
    ¬ (EJRk (inst g k) (θ * (1 / 2)) k (pre g k) ∨ EJRPlusK (inst g k) (θ * (1 / 2)) k (pre g k)) := by
  have hBn : (inst g k).budget / ((4 * g + 6 : ℕ) : ℝ) = 1 := by
    rw [budget_eq]; push_cast; field_simp
  have hcG : ((suppG g).card : ℝ) = g := by rw [card_suppG]
  have hthr : θ * (1 / 2) * ((suppG g).card : ℝ) * (inst g k).budget / ((4 * g + 6 : ℕ) : ℝ) = θ * g / 2 := by
    rw [mul_div_assoc, hBn, hcG]; ring
  rintro (h | h)
  · set T : Finset (Pj g k) := Finset.univ.map (qEmb g k) with hT
    have hTc : costSet (inst g k) T = (k : ℝ) + 1 := by
      rw [hT, costSet, Finset.sum_map]
      have hq1 : ∀ x : Fin (k + 1), (inst g k).cost ((qEmb g k) x) = 1 := fun x => cost_some (Sum.inr x)
      simp only [hq1]; simp
    have hcoh : IsCohesive (inst g k) (θ * (1 / 2)) (suppG g) T := by
      refine ⟨G_nonempty hg, fun x hx => ?_, ?_⟩
      · simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, qEmb,
          Function.Embedding.coeFn_mk] at hx
        obtain ⟨s, rfl⟩ := hx
        exact q_common _ ⟨s, rfl⟩
      · rw [hTc, hthr]; exact hθg
    rcases h (suppG g) T hcoh with h1 | ⟨i, hi, Q, hQ, hQk, hlt⟩
    · have hTP : T ∩ pre g k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter] at hx
        simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, qEmb,
          Function.Embedding.coeFn_mk] at hx
        obtain ⟨⟨s, rfl⟩, h2⟩ := hx
        exact q_notMem_pre s h2
      rw [hTP] at h1
      simp [hT] at h1
    · have hi' : i.val < g := by simpa [suppG] using hi
      have hQs : Q ⊆ (inst g k).approvals i := fun x hx => (Finset.mem_sdiff.1 (hQ hx)).1
      rw [hTc, costSet_of_sub i hi' Q hQs] at hlt
      have hs := sat_le (k := k) i hi'
      have hQk' : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
      linarith
  · set Q : Finset (Pj g k) := Finset.univ.map (qEmb' g k) with hQ
    have hQsub : Q ⊆ commonApproved (inst g k) (suppG g) \ pre g k := by
      intro x hx
      simp only [hQ, Finset.mem_map, Finset.mem_univ, true_and, qEmb',
        Function.Embedding.coeFn_mk] at hx
      obtain ⟨s, rfl⟩ := hx
      exact Finset.mem_sdiff.2 ⟨q_common _ ⟨_, rfl⟩, q_notMem_pre _⟩
    have hQcard : Q.card = k := by simp [hQ]
    obtain ⟨i, hi, hlt⟩ := h (suppG g) (G_nonempty hg) Q hQsub hQcard
    have hi' : i.val < g := by simpa [suppG] using hi
    have hQs : Q ⊆ (inst g k).approvals i := fun x hx =>
      (mem_appr i x).2 (by
        simp only [hQ, Finset.mem_map, Finset.mem_univ, true_and, qEmb',
          Function.Embedding.coeFn_mk] at hx
        obtain ⟨s, rfl⟩ := hx
        exact hi)
    rw [hthr, costSet_of_sub i hi' Q hQs, hQcard] at hlt
    have hs := sat_le (k := k) i hi'
    linarith

end MixedPB.MSWeakAlpha

open MixedPB MixedPB.MSWeakAlpha in
theorem solution (k : ℕ) (θ : ℝ) (hθ : 0 < θ) (v : GreedyVariant) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hbudget : I.budget = costSet I pre + α * I.budget)
      (hstyle : IsMESStyleSupportOrderPayment I I.budget pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRk I (θ * α) k Pstar ∨ EJRPlusK I (θ * α) k Pstar) := by
  intro h
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ, g = ⌈2 * ((k : ℝ) + 1) / θ⌉₊ + 1 := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have : NeZero g := ⟨by omega⟩
  have hθg : (k : ℝ) + 1 ≤ θ * g / 2 := by
    have h1 : 2 * ((k : ℝ) + 1) / θ ≤ (⌈2 * ((k : ℝ) + 1) / θ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 * ((k : ℝ) + 1) / θ ≤ g := by rw [hgdef]; push_cast; linarith
    rw [div_le_iff₀ hθ] at h2; linarith
  have hbud : (inst g k).budget = costSet (inst g k) (pre g k) + 1 / 2 * (inst g k).budget := by
    rw [costSet_pre, budget_eq]; ring
  exact violation g k hg θ hθg
    (h (inst g k) (2 * (g : ℝ) + 3) (by positivity) (pre g k) (pre g k) (1 / 2) (πv g) (bv g)
      (greedy g k v) hbud (style g k) (profile g k) (mes g k))
