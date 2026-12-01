-- Prove2me | solution 1 for BvH16.proposition_2_1_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:25:10.555418+00:00
-- url     : https://prove2.me/submissions/d827f4f3-9fd6-41b4-b692-2b0da5c00cc0

import Mathlib

open Finset

namespace BvH16.Comb

section Peel
set_option linter.unusedSectionVars false
variable {α : Type*} [Fintype α]

/-- The prefix `u_0, …, u_t` of a tuple `u : Fin (k+1) → α`, for a step `t : Fin k`. -/
def pre {k : ℕ} (u : Fin (k + 1) → α) (t : Fin k) : Fin (t.1 + 1) → α :=
  fun i => u (Fin.castLE (by omega) i)

/-- Weight of a tuple: product over steps `t` of a factor depending on the prefix and the
next entry. -/
def wt (S : (t : ℕ) → (Fin (t + 1) → α) → α → ℝ) {k : ℕ} (u : Fin (k + 1) → α) : ℝ :=
  ∏ t : Fin k, S t.1 (pre u t) (u t.succ)

lemma pre_snoc_castSucc {k : ℕ} (u : Fin (k + 1) → α) (b : α) (t : Fin k) :
    pre (Fin.snoc u b : Fin (k + 2) → α) t.castSucc = pre u t := by
  funext i
  simp only [pre]
  have : (Fin.castLE (by omega) i : Fin (k + 2)) = Fin.castSucc (Fin.castLE (by omega) i) := by
    ext; simp
  rw [this, Fin.snoc_castSucc]

lemma pre_snoc_last {k : ℕ} (u : Fin (k + 1) → α) (b : α) :
    pre (Fin.snoc u b : Fin (k + 2) → α) (Fin.last k) = u := by
  funext i
  simp only [pre]
  have : (Fin.castLE (by simp) i : Fin (k + 2)) = Fin.castSucc i := by
    ext; simp
  rw [this, Fin.snoc_castSucc]

lemma wt_snoc (S : (t : ℕ) → (Fin (t + 1) → α) → α → ℝ) {k : ℕ} (u : Fin (k + 1) → α)
    (b : α) : wt S (Fin.snoc u b : Fin (k + 2) → α) = wt S u * S k u b := by
  unfold wt
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [pre_snoc_castSucc]
    congr 1
    have : (t.castSucc.succ : Fin (k + 2)) = Fin.castSucc t.succ := by ext; simp
    rw [this, Fin.snoc_castSucc]
  · rw [pre_snoc_last]
    have : ((Fin.last k).succ : Fin (k + 2)) = Fin.last (k + 1) := by ext; simp
    rw [this, Fin.snoc_last]
    rfl

theorem peel (S : (t : ℕ) → (Fin (t + 1) → α) → α → ℝ) (R : ℕ → ℝ)
    (hS0 : ∀ t f b, 0 ≤ S t f b) (hR : ∀ t f, ∑ b, S t f b ≤ R t) (hR0 : ∀ t, 0 ≤ R t) :
    ∀ k, ∑ u : Fin (k + 1) → α, wt S u ≤ Fintype.card α * ∏ t ∈ range k, R t := by
  have hwt0 : ∀ {k : ℕ} (u : Fin (k + 1) → α), 0 ≤ wt S u := fun u =>
    Finset.prod_nonneg fun t _ => hS0 _ _ _
  intro k
  induction k with
  | zero =>
    have h1 : ∀ u : Fin (0 + 1) → α, wt S u = 1 := fun u => by
      unfold wt; exact Finset.prod_of_isEmpty _
    rw [Finset.sum_congr rfl fun u _ => h1 u]
    simp
  | succ k ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (k + 2) => α).sum_comp, Fintype.sum_prod_type]
    calc ∑ b : α, ∑ u : Fin (k + 1) → α, wt S (Fin.snoc u b : Fin (k + 2) → α)
        = ∑ u : Fin (k + 1) → α, wt S u * ∑ b, S k u b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => wt_snoc S u b
      _ ≤ ∑ u : Fin (k + 1) → α, wt S u * R k :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hR k u) (hwt0 u)
      _ = (∑ u : Fin (k + 1) → α, wt S u) * R k := by rw [Finset.sum_mul]
      _ ≤ (Fintype.card α * ∏ t ∈ range k, R t) * R k :=
          mul_le_mul_of_nonneg_right ih (hR0 k)
      _ = Fintype.card α * ∏ t ∈ range (k + 1), R t := by
          rw [Finset.prod_range_succ]; ring

end Peel

end BvH16.Comb


open Finset
open scoped Classical

namespace BvH16.Comb

section Walk
variable {α β : Type*}

/-- The (undirected) edge traversed at step `t` of a walk `v_0 → v_1 → ⋯ → v_L`. -/
noncomputable def step {L : ℕ} (v : Fin (L + 1) → α) (t : Fin L) : Sym2 α :=
  s(v t.castSucc, v t.succ)

/-- Number of times the walk traverses the edge `e`. -/
noncomputable def mult {L : ℕ} (v : Fin (L + 1) → α) (e : Sym2 α) : ℕ :=
  (univ.filter fun t => step v t = e).card

/-- A walk is even if it traverses every edge an even number of times. -/
def IsEven {L : ℕ} (v : Fin (L + 1) → α) : Prop := ∀ e, Even (mult v e)

/-- A walk is closed if it ends where it starts. -/
def Closed {L : ℕ} (v : Fin (L + 1) → α) : Prop := v 0 = v (Fin.last L)

/-- Position `j` visits a vertex for the first time. -/
def IsNew {L : ℕ} (v : Fin (L + 1) → α) (j : Fin (L + 1)) : Prop := ∀ i, i < j → v i ≠ v j

/-- The kernel (equality pattern) of a walk. -/
def ker {L : ℕ} (v : Fin (L + 1) → α) : Fin (L + 1) → Fin (L + 1) → Prop := fun i j => v i = v j

lemma ker_comp {L : ℕ} (v : Fin (L + 1) → α) (θ : α → β) (hθ : Function.Injective θ) :
    ker (θ ∘ v) = ker v := by
  funext i j; simp [ker, hθ.eq_iff]

lemma isNew_iff_ker {L : ℕ} {v : Fin (L + 1) → α} {w : Fin (L + 1) → β} (h : ker v = ker w)
    (j : Fin (L + 1)) : IsNew v j ↔ IsNew w j := by
  have h' : ∀ i j, v i = v j ↔ w i = w j := fun i j => by
    have := congrFun (congrFun h i) j; simp only [ker] at this; rw [this]
  simp only [IsNew]
  exact forall_congr' fun i => imp_congr_right fun _ => not_congr (h' i j)

lemma closed_iff_ker {L : ℕ} {v : Fin (L + 1) → α} {w : Fin (L + 1) → β} (h : ker v = ker w) :
    Closed v ↔ Closed w := by
  have := congrFun (congrFun h 0) (Fin.last L); simp only [ker] at this
  simp only [Closed, this]

lemma step_eq_step_iff {L : ℕ} (v : Fin (L + 1) → α) (t t' : Fin L) :
    step v t' = step v t ↔
      (v t'.castSucc = v t.castSucc ∧ v t'.succ = v t.succ) ∨
        (v t'.castSucc = v t.succ ∧ v t'.succ = v t.castSucc) := by
  simp only [step, Sym2.eq_iff]

lemma mult_eq_zero_of_not_mem {L : ℕ} (v : Fin (L + 1) → α) (e : Sym2 α)
    (he : ∀ t, step v t ≠ e) : mult v e = 0 := by
  simp [mult, he]

lemma isEven_iff {L : ℕ} (v : Fin (L + 1) → α) :
    IsEven v ↔ ∀ t, Even (mult v (step v t)) := by
  constructor
  · intro h t; exact h _
  · intro h e
    by_cases he : ∃ t, step v t = e
    · obtain ⟨t, rfl⟩ := he; exact h t
    · push Not at he; rw [mult_eq_zero_of_not_mem v e he]; exact ⟨0, rfl⟩

lemma mult_step_ker {L : ℕ} {v : Fin (L + 1) → α} {w : Fin (L + 1) → β} (h : ker v = ker w)
    (t : Fin L) : mult v (step v t) = mult w (step w t) := by
  have h' : ∀ i j, v i = v j ↔ w i = w j := fun i j => by
    have := congrFun (congrFun h i) j; simp only [ker] at this; rw [this]
  unfold mult
  congr 1
  ext t'
  simp only [mem_filter, mem_univ, true_and, step_eq_step_iff, h']

lemma isEven_iff_ker {L : ℕ} {v : Fin (L + 1) → α} {w : Fin (L + 1) → β} (h : ker v = ker w) :
    IsEven v ↔ IsEven w := by
  rw [isEven_iff, isEven_iff]
  simp only [mult_step_ker h]

lemma step_ne_of_lt_new {L : ℕ} (v : Fin (L + 1) → α) {t1 t2 : Fin L} (hlt : t1 < t2)
    (h2 : IsNew v t2.succ) : step v t1 ≠ step v t2 := by
  intro heq
  have heq' := heq.symm
  rw [step_eq_step_iff] at heq'
  have hA : t1.castSucc < t2.succ := by rw [Fin.lt_def]; simp; omega
  have hB : t1.succ < t2.succ := by rw [Fin.lt_def]; simp; exact hlt
  rcases heq' with ⟨-, hb⟩ | ⟨-, hb⟩
  · exact h2 _ hB hb.symm
  · exact h2 _ hA hb.symm

/-- The edges of the first-visit steps are pairwise distinct. -/
lemma step_injOn_new {L : ℕ} (v : Fin (L + 1) → α) :
    Set.InjOn (step v) {t | IsNew v t.succ} := by
  intro t1 h1 t2 h2 heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact step_ne_of_lt_new v hlt h2 heq
  · exact step_ne_of_lt_new v hlt h1 heq.symm

/-- In an even walk the number of first-visit steps is at most half the length. -/
lemma two_mul_card_new_le {L : ℕ} (v : Fin (L + 1) → α) (hv : IsEven v) :
    2 * (univ.filter fun t : Fin L => IsNew v t.succ).card ≤ L := by
  set N := univ.filter fun t : Fin L => IsNew v t.succ
  have hinj : Set.InjOn (step v) (N : Set (Fin L)) := by
    intro a ha b hb; exact step_injOn_new v (by simpa [N] using ha) (by simpa [N] using hb)
  have hcardE : (N.image (step v)).card = N.card := card_image_of_injOn hinj
  have hmult2 : ∀ e ∈ N.image (step v), 2 ≤ mult v e := by
    intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.mp he
    have h1 : 1 ≤ mult v (step v t) := by
      unfold mult; apply card_pos.mpr; exact ⟨t, by simp⟩
    obtain ⟨k, hk⟩ := hv (step v t)
    omega
  have htot : L = ∑ e ∈ (univ : Finset (Fin L)).image (step v), mult v e := by
    have := card_eq_sum_card_image (step v) (univ : Finset (Fin L))
    simpa [mult] using this
  calc 2 * N.card = ∑ _e ∈ N.image (step v), 2 := by rw [sum_const, hcardE, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ N.image (step v), mult v e := sum_le_sum hmult2
    _ ≤ ∑ e ∈ (univ : Finset (Fin L)).image (step v), mult v e :=
        sum_le_sum_of_subset_of_nonneg (image_subset_image (subset_univ _))
          (fun _ _ _ => Nat.zero_le _)
    _ = L := htot.symm

/-- The number of distinct vertices of a walk equals the number of first-visit positions. -/
lemma card_image_eq_card_new {L : ℕ} [DecidableEq α] (v : Fin (L + 1) → α) :
    (univ.image v).card = (univ.filter fun j => IsNew v j).card := by
  symm
  apply card_bij (fun j _ => v j)
  · intro j _; simp
  · intro a ha b hb hab
    simp only [mem_filter, mem_univ, true_and] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hb a hlt hab
    · exact ha b hlt hab.symm
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    -- the first occurrence of `v j`
    let S := univ.filter fun i => v i = v j
    have hS : S.Nonempty := ⟨j, by simp [S]⟩
    refine ⟨S.min' hS, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro i hi heq
      have hmem : S.min' hS ∈ S := min'_mem S hS
      have hiS : i ∈ S := by
        simp only [S, mem_filter, mem_univ, true_and] at hmem ⊢; rw [heq, hmem]
      exact absurd (min'_le S i hiS) (not_le.mpr hi)
    · have := min'_mem S hS; simpa [S] using this

/-- Position `0` is always new; the remaining new positions are the successors of the
first-visit steps. -/
lemma card_new_eq {L : ℕ} (v : Fin (L + 1) → α) :
    (univ.filter fun j => IsNew v j).card =
      (univ.filter fun t : Fin L => IsNew v t.succ).card + 1 := by
  have h0 : IsNew v 0 := fun i hi => absurd hi (Fin.not_lt_zero i)
  rw [Fin.univ_succ, filter_cons, if_pos h0, card_cons, filter_map, card_map]
  rfl

end Walk

end BvH16.Comb


open Finset
open scoped Classical

namespace BvH16.Comb

section Shape

variable {n : ℕ} {L : ℕ}

/-- The step factor used for the peeling bound attached to a kernel `κ`. -/
noncomputable def Sk (κ : Fin (L + 1) → Fin (L + 1) → Prop) (V : Sym2 (Fin n) → ℝ) :
    (t : ℕ) → (Fin (t + 1) → Fin n) → Fin n → ℝ :=
  fun t pre b =>
    if h : t < L then
      (if (∀ i : Fin (L + 1), i < ⟨t + 1, by omega⟩ → ¬ κ i ⟨t + 1, by omega⟩) then
        V s(pre (Fin.last t), b)
      else if hx : ∃ i : Fin (t + 1), κ (Fin.castLE (by omega) i) ⟨t + 1, by omega⟩ then
        (if b = pre hx.choose then 1 else 0)
      else 0)
    else 1

noncomputable def Rk (κ : Fin (L + 1) → Fin (L + 1) → Prop) (σ2 : ℝ) (t : ℕ) : ℝ :=
  if h : t < L then
    (if (∀ i : Fin (L + 1), i < ⟨t + 1, by omega⟩ → ¬ κ i ⟨t + 1, by omega⟩) then σ2 else 1)
  else n

lemma Sk_nonneg (κ : Fin (L + 1) → Fin (L + 1) → Prop) (V : Sym2 (Fin n) → ℝ)
    (hV0 : ∀ e, 0 ≤ V e) (t : ℕ) (pre : Fin (t + 1) → Fin n) (b : Fin n) :
    0 ≤ Sk κ V t pre b := by
  unfold Sk
  split_ifs <;> first | exact hV0 _ | norm_num

lemma Sk_sum (κ : Fin (L + 1) → Fin (L + 1) → Prop) (V : Sym2 (Fin n) → ℝ) (σ2 : ℝ)
    (hrow : ∀ a, ∑ b, V s(a, b) ≤ σ2) (t : ℕ) (pre : Fin (t + 1) → Fin n) :
    ∑ b, Sk κ V t pre b ≤ Rk (n := n) κ σ2 t := by
  unfold Sk Rk
  by_cases h : t < L
  · simp only [dif_pos h]
    by_cases hn : ∀ i : Fin (L + 1), i < ⟨t + 1, by omega⟩ → ¬ κ i ⟨t + 1, by omega⟩
    · simp only [if_pos hn]; exact hrow _
    · simp only [if_neg hn]
      by_cases hx : ∃ i : Fin (t + 1), κ (Fin.castLE (by omega) i) ⟨t + 1, by omega⟩
      · simp only [dif_pos hx]; rw [Finset.sum_ite_eq']; simp
      · simp only [dif_neg hx]; simp
  · simp only [dif_neg h]; simp

lemma wt_Sk_eq (V : Sym2 (Fin n) → ℝ) (v : Fin (L + 1) → Fin n) :
    wt (Sk (ker v) V) v = ∏ t ∈ univ.filter (fun t : Fin L => IsNew v t.succ), V (step v t) := by
  unfold wt
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold Sk
  rw [dif_pos t.2]
  have hsucc : (⟨t.1 + 1, by omega⟩ : Fin (L + 1)) = t.succ := by ext; simp
  by_cases hnew : IsNew v t.succ
  · have hn : ∀ i : Fin (L + 1), i < ⟨t.1 + 1, by omega⟩ → ¬ ker v i ⟨t.1 + 1, by omega⟩ := by
      rw [hsucc]; intro i hi; exact hnew i hi
    rw [if_pos hn, if_pos hnew]
    congr 1
  · have hn : ¬ ∀ i : Fin (L + 1), i < ⟨t.1 + 1, by omega⟩ → ¬ ker v i ⟨t.1 + 1, by omega⟩ := by
      rw [hsucc]; exact hnew
    rw [if_neg hn, if_neg hnew]
    have hx : ∃ i : Fin (t.1 + 1), ker v (Fin.castLE (by omega) i) ⟨t.1 + 1, by omega⟩ := by
      simp only [IsNew, not_forall, not_not] at hnew
      obtain ⟨i, hi, heq⟩ := hnew
      refine ⟨⟨i.1, ?_⟩, ?_⟩
      · have := Fin.lt_def.mp hi; simp at this; omega
      · simp only [ker]; rw [hsucc]; convert heq using 2; exact Fin.ext (by simp)
    rw [dif_pos hx, if_pos]
    have hc := hx.choose_spec
    simp only [ker] at hc
    simp only [pre]
    exact (hc.trans (congrArg v hsucc)).symm

lemma prod_Rk (v0 : Fin (L + 1) → Fin n) (σ2 : ℝ) :
    ∏ t ∈ range L, Rk (n := n) (ker v0) σ2 t =
      σ2 ^ (univ.filter (fun t : Fin L => IsNew v0 t.succ)).card := by
  rw [← Fin.prod_univ_eq_prod_range]
  have h : ∀ t : Fin L, Rk (n := n) (ker v0) σ2 t = if IsNew v0 t.succ then σ2 else 1 := by
    intro t
    unfold Rk
    rw [dif_pos t.2]
    have hsucc : (⟨t.1 + 1, by omega⟩ : Fin (L + 1)) = t.succ := by ext; simp
    rw [hsucc]
    exact if_congr Iff.rfl rfl rfl
  simp_rw [h]
  rw [Finset.prod_ite, prod_const_one, mul_one, prod_const]

/-- The peeling bound on the walks of a given kernel. -/
lemma fiber_bound (V : Sym2 (Fin n) → ℝ) (hV0 : ∀ e, 0 ≤ V e) (σ2 : ℝ) (hσ2 : 0 ≤ σ2)
    (hrow : ∀ a, ∑ b, V s(a, b) ≤ σ2) (v0 : Fin (L + 1) → Fin n) (A : Finset (Fin (L + 1) → Fin n)) :
    ∑ v ∈ A.filter (fun v => ker v = ker v0),
        ∏ t ∈ univ.filter (fun t : Fin L => IsNew v t.succ), V (step v t) ≤
      n * σ2 ^ (univ.filter (fun t : Fin L => IsNew v0 t.succ)).card := by
  have hwt0 : ∀ v : Fin (L + 1) → Fin n, 0 ≤ wt (Sk (ker v0) V) v := fun v =>
    Finset.prod_nonneg fun t _ => Sk_nonneg _ V hV0 _ _ _
  calc ∑ v ∈ A.filter (fun v => ker v = ker v0),
        ∏ t ∈ univ.filter (fun t : Fin L => IsNew v t.succ), V (step v t)
      = ∑ v ∈ A.filter (fun v => ker v = ker v0), wt (Sk (ker v0) V) v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hk : ker v = ker v0 := (mem_filter.mp hv).2
        rw [← hk, wt_Sk_eq]
    _ ≤ ∑ v : Fin (L + 1) → Fin n, wt (Sk (ker v0) V) v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hwt0 v)
    _ ≤ Fintype.card (Fin n) * ∏ t ∈ range L, Rk (n := n) (ker v0) σ2 t := by
        apply peel _ _ (Sk_nonneg _ V hV0) (Sk_sum _ V σ2 hrow)
        intro t; unfold Rk; split_ifs <;> first | exact hσ2 | norm_num
    _ = n * σ2 ^ (univ.filter (fun t : Fin L => IsNew v0 t.succ)).card := by
        rw [prod_Rk, Fintype.card_fin]

/-- Lower bound on the number of walks with a prescribed kernel in `Fin r`. -/
lemma count_lower {r : ℕ} (v0 : Fin (L + 1) → Fin n) (B : Finset (Fin (L + 1) → Fin r))
    (hB : ∀ w : Fin (L + 1) → Fin r, ker w = ker v0 → w ∈ B) :
    r.descFactorial ((univ.filter (fun t : Fin L => IsNew v0 t.succ)).card + 1) ≤
      (B.filter (fun w => ker w = ker v0)).card := by
  set I := univ.image v0 with hI
  have hcardI : I.card = (univ.filter (fun t : Fin L => IsNew v0 t.succ)).card + 1 := by
    rw [hI, card_image_eq_card_new, card_new_eq]
  let Φ : (I ↪ Fin r) → (Fin (L + 1) → Fin r) := fun θ j => θ ⟨v0 j, mem_image_of_mem _ (mem_univ j)⟩
  have hker : ∀ θ, ker (Φ θ) = ker v0 := by
    intro θ; funext i j
    simp only [ker, Φ, θ.injective.eq_iff, Subtype.mk.injEq]
  have hinj : Function.Injective Φ := by
    intro θ1 θ2 h
    ext ⟨x, hx⟩
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    have := congrFun h j
    simp only [Φ] at this
    rw [this]
  have hcard : Fintype.card (I ↪ Fin r) = r.descFactorial I.card := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  rw [← hcardI, ← hcard, ← card_univ]
  apply card_le_card_of_injOn Φ
  · intro θ _
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hB _ (hker θ), hker θ⟩
  · intro a _ b _ h; exact hinj h

lemma arith_desc (n r c p : ℕ) (σ2 : ℝ) (hσ2 : 0 ≤ σ2) (hc : c ≤ p) (hr : σ2 + p ≤ r)
    (hr1 : 1 ≤ r) :
    (n : ℝ) * σ2 ^ c ≤ (n / r : ℝ) * r.descFactorial (c + 1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul]
  have hrpos : (0 : ℝ) < (r' + 1 : ℕ) := by positivity
  rw [show (n / ((r' + 1 : ℕ) : ℝ)) * (((r' + 1 : ℕ) : ℝ) * (r'.descFactorial c : ℝ)) =
      n * (r'.descFactorial c : ℝ) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc σ2 ^ c = ∏ _i ∈ range c, σ2 := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range c, ((r' - i : ℕ) : ℝ) := by
        apply prod_le_prod (fun _ _ => hσ2)
        intro i hi
        have hi' : i < c := mem_range.mp hi
        have hle : i ≤ r' := by
          have : (p : ℝ) ≤ (r' + 1 : ℕ) := by linarith
          have : p ≤ r' + 1 := by exact_mod_cast this
          omega
        rw [Nat.cast_sub hle]
        have : ((r' + 1 : ℕ) : ℝ) = r' + 1 := by push_cast; ring
        have hip : (i : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : i + 1 ≤ p)
        linarith

/-- **The combinatorial core of the comparison principle.** -/
theorem comb_main (n r p : ℕ) (hp : 1 ≤ p) (V : Sym2 (Fin n) → ℝ) (hV0 : ∀ e, 0 ≤ V e)
    (σ2 : ℝ) (hrow : ∀ a, ∑ b, V s(a, b) ≤ σ2) (hr : σ2 + p ≤ r) :
    ∑ v ∈ univ.filter (fun v : Fin (2 * p + 1) → Fin n => Closed v ∧ IsEven v),
        ∏ t ∈ univ.filter (fun t : Fin (2 * p) => IsNew v t.succ), V (step v t) ≤
      (n / r : ℝ) * (univ.filter (fun w : Fin (2 * p + 1) → Fin r => Closed w ∧ IsEven w)).card := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : (univ.filter (fun v : Fin (2 * p + 1) → Fin 0 => Closed v ∧ IsEven v)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v; exact (v 0).elim0
    rw [this, sum_empty]; simp
  have hσ2 : 0 ≤ σ2 := le_trans (sum_nonneg fun b _ => hV0 _) (hrow ⟨0, hn⟩)
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    exact_mod_cast this
  set A := univ.filter (fun v : Fin (2 * p + 1) → Fin n => Closed v ∧ IsEven v) with hA
  set B := univ.filter (fun w : Fin (2 * p + 1) → Fin r => Closed w ∧ IsEven w) with hB
  set f : (Fin (2 * p + 1) → Fin n) → ℝ :=
    fun v => ∏ t ∈ univ.filter (fun t : Fin (2 * p) => IsNew v t.succ), V (step v t) with hf
  rw [← sum_fiberwise_of_maps_to (g := ker) (t := A.image ker) (fun v hv => mem_image_of_mem _ hv)]
  have hkey : ∀ κ ∈ A.image ker, ∑ v ∈ A.filter (fun v => ker v = κ), f v ≤
      (n / r : ℝ) * (B.filter (fun w => ker w = κ)).card := by
    intro κ hκ
    obtain ⟨v0, hv0A, rfl⟩ := mem_image.mp hκ
    have hv0 := (mem_filter.mp hv0A).2
    set c := (univ.filter (fun t : Fin (2 * p) => IsNew v0 t.succ)).card with hc
    have hcp : c ≤ p := by
      have := two_mul_card_new_le v0 hv0.2; omega
    calc ∑ v ∈ A.filter (fun v => ker v = ker v0), f v ≤ n * σ2 ^ c :=
          fiber_bound V hV0 σ2 hσ2 hrow v0 A
      _ ≤ (n / r : ℝ) * r.descFactorial (c + 1) := arith_desc n r c p σ2 hσ2 hcp hr hr1
      _ ≤ (n / r : ℝ) * (B.filter (fun w => ker w = ker v0)).card := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast count_lower v0 B (fun w hw => by
            simp only [hB, mem_filter, mem_univ, true_and]
            exact ⟨(closed_iff_ker hw).mpr hv0.1, (isEven_iff_ker hw).mpr hv0.2⟩)
  calc ∑ κ ∈ A.image ker, ∑ v ∈ A.filter (fun v => ker v = κ), f v
      ≤ ∑ κ ∈ A.image ker, (n / r : ℝ) * (B.filter (fun w => ker w = κ)).card :=
        sum_le_sum hkey
    _ = (n / r : ℝ) * ∑ κ ∈ A.image ker, ((B.filter (fun w => ker w = κ)).card : ℝ) := by
        rw [mul_sum]
    _ ≤ (n / r : ℝ) * B.card := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : ∑ κ ∈ A.image ker, (B.filter (fun w => ker w = κ)).card =
            (B.filter (fun w => ker w ∈ A.image ker)).card := by
          have H : Set.MapsTo (ker (L := 2 * p) (α := Fin r))
              ((B.filter (fun w => ker w ∈ A.image ker) : Finset (Fin (2 * p + 1) → Fin r)) :
                Set (Fin (2 * p + 1) → Fin r))
              ((A.image ker : Finset (Fin (2 * p + 1) → Fin (2 * p + 1) → Prop)) :
                Set (Fin (2 * p + 1) → Fin (2 * p + 1) → Prop)) := fun w hw => by
            rw [mem_coe] at hw ⊢; exact (mem_filter.mp hw).2
          rw [card_eq_sum_card_fiberwise H]
          refine sum_congr rfl fun κ hκ => ?_
          congr 1; ext w; simp only [mem_filter]
          constructor
          · rintro ⟨hw, rfl⟩; exact ⟨⟨hw, hκ⟩, rfl⟩
          · rintro ⟨⟨hw, -⟩, h⟩; exact ⟨hw, h⟩
        exact_mod_cast h1 ▸ card_filter_le _ _

end Shape

end BvH16.Comb


open Finset
open scoped Classical

namespace BvH16.Comb

lemma prod_snoc_walk {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin (k + 1) → Fin n)
    (x : Fin n) :
    ∏ t : Fin (k + 1), A ((Fin.snoc y x : Fin (k + 2) → Fin n) t.castSucc)
        ((Fin.snoc y x : Fin (k + 2) → Fin n) t.succ) =
      (∏ t : Fin k, A (y t.castSucc) (y t.succ)) * A (y (Fin.last k)) x := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have : (t.castSucc.succ : Fin (k + 2)) = Fin.castSucc t.succ := by ext; simp
    rw [Fin.snoc_castSucc, this, Fin.snoc_castSucc]
  · have : ((Fin.last k).succ : Fin (k + 2)) = Fin.last (k + 1) := by ext; simp
    rw [Fin.snoc_castSucc, this, Fin.snoc_last]

/-- Walk expansion of a matrix power. -/
lemma pow_apply_walk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (a b : Fin n), (A ^ k) a b = ∑ v : Fin (k + 1) → Fin n,
      (if v 0 = a ∧ v (Fin.last k) = b then ∏ t : Fin k, A (v t.castSucc) (v t.succ) else 0) := by
  intro k
  induction k with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (fun _ => a)]
    · simp
    · intro v _ hv
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hv (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h1)
    · simp
  | succ k ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.snocEquiv fun _ : Fin (k + 2) => Fin n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply]
    have h0 : ∀ (y : Fin (k + 1) → Fin n) (x : Fin n),
        (Fin.snoc y x : Fin (k + 2) → Fin n) 0 = y 0 := fun y x => by
      have : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
      rw [this, Fin.snoc_castSucc]
    simp_rw [h0, Fin.snoc_last, prod_snoc_walk]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y 0 = a
    · simp only [hy, true_and, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
      simp
    · simp [hy]

/-- Walk expansion of the trace of a matrix power. -/
lemma trace_pow_walk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (A ^ k).trace = ∑ v : Fin (k + 1) → Fin n,
      (if Closed v then ∏ t : Fin k, A (v t.castSucc) (v t.succ) else 0) := by
  rw [Matrix.trace]
  simp only [Matrix.diag]
  simp_rw [pow_apply_walk A k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : Closed v
  · rw [if_pos hv, Finset.sum_eq_single (v 0)]
    · rw [if_pos ⟨rfl, hv.symm⟩]
    · intro a _ ha; rw [if_neg]; rintro ⟨h, -⟩; exact ha h.symm
    · simp
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hv (h1.trans h2.symm)

end BvH16.Comb


open MeasureTheory ProbabilityTheory

namespace BvH16.P21

/-- Integrability of powers under the standard Gaussian. -/
lemma gauss_pow_int (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : NNReal)).integrable_norm_pow'
  have h2 : Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using h
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]

lemma gauss_odd (k : ℕ) (hk : Odd k) : ∫ x, x ^ k ∂(gaussianReal 0 1) = 0 := by
  have h1 : ∫ x, x ^ k ∂((gaussianReal 0 1).map (fun x => -x)) =
      ∫ x, (-x) ^ k ∂(gaussianReal 0 1) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [gaussianReal_map_neg, neg_zero] at h1
  simp only [hk.neg_pow, integral_neg] at h1
  linarith

lemma gauss_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  rw [← h]; simp

lemma gauss_even_ge (m : ℕ) : 1 ≤ ∫ x, x ^ (2 * m) ∂(gaussianReal 0 1) := by
  have hb : ∀ x : ℝ, 1 + (m : ℝ) * (x ^ 2 - 1) ≤ x ^ (2 * m) := by
    intro x
    have := one_add_le_pow_of_two_add_nonneg (a := x ^ 2 - 1) (by nlinarith [sq_nonneg x]) m
    rw [pow_mul]; simpa using this
  have hi : Integrable (fun x : ℝ => 1 + (m : ℝ) * (x ^ 2 - 1)) (gaussianReal 0 1) :=
    (integrable_const _).add (((gauss_pow_int 2).sub (integrable_const _)).const_mul _)
  have := integral_mono hi (gauss_pow_int (2 * m)) hb
  have e : ∫ x, (1 + (m : ℝ) * (x ^ 2 - 1)) ∂(gaussianReal 0 1) = 1 := by
    have i2 : Integrable (fun x : ℝ => (m : ℝ) * (x ^ 2 - 1)) (gaussianReal 0 1) :=
      ((gauss_pow_int 2).sub (integrable_const _)).const_mul _
    rw [integral_add (integrable_const _) i2, integral_const_mul,
      integral_sub (gauss_pow_int 2) (integrable_const _), gauss_sq]
    simp
  linarith

lemma gauss_mom_nonneg (k : ℕ) : 0 ≤ ∫ x, x ^ k ∂(gaussianReal 0 1) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk
  · rw [hm, ← two_mul]; linarith [gauss_even_ge m]
  · rw [gauss_odd k hk]

section Bdd
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma bdd_pow_int {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) (k : ℕ) :
    Integrable (fun ω => X ω ^ k) P := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) h

omit [IsProbabilityMeasure P] in
lemma sym_odd {X : Ω → ℝ} (hX : Measurable X) (hs : P.map X = P.map (fun ω => -X ω))
    (k : ℕ) (hk : Odd k) : ∫ ω, X ω ^ k ∂P = 0 := by
  have h1 : ∫ x, x ^ k ∂(P.map X) = ∫ ω, X ω ^ k ∂P :=
    integral_map hX.aemeasurable (by fun_prop)
  have h2 : ∫ x, x ^ k ∂(P.map (fun ω => -X ω)) = ∫ ω, (-X ω) ^ k ∂P :=
    integral_map hX.neg.aemeasurable (by fun_prop)
  rw [hs, h2] at h1
  simp only [hk.neg_pow, integral_neg] at h1
  linarith

lemma bdd_even {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ ∫ ω, X ω ^ (2 * m) ∂P ∧ ∫ ω, X ω ^ (2 * m) ∂P ≤ ∫ ω, X ω ^ 2 ∂P := by
  refine ⟨integral_nonneg fun ω => by rw [pow_mul]; positivity, ?_⟩
  refine integral_mono_ae (bdd_pow_int hX hb _) (bdd_pow_int hX hb _) ?_
  filter_upwards [hb] with ω h
  have h2 : X ω ^ 2 ≤ 1 := by nlinarith [abs_le.mp h, sq_abs (X ω)]
  rw [pow_mul]
  calc (X ω ^ 2) ^ m ≤ (X ω ^ 2) ^ 1 :=
        pow_le_pow_of_le_one (sq_nonneg _) h2 hm
    _ = X ω ^ 2 := pow_one _

lemma bdd_sq_le {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) :
    ∫ ω, X ω ^ 2 ∂P ≤ 1 := by
  have : ∫ ω, X ω ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := by
    refine integral_mono_ae (bdd_pow_int hX hb _) (integrable_const _) ?_
    filter_upwards [hb] with ω h
    nlinarith [abs_le.mp h, sq_abs (X ω)]
  simpa using this

end Bdd

end BvH16.P21


open MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace BvH16.P21
open BvH16.Comb

variable {n : ℕ}

lemma prod_step_eq {M : Type*} [CommMonoid M] {L : ℕ} (v : Fin (L + 1) → Fin n)
    (f : Sym2 (Fin n) → M) :
    ∏ t : Fin L, f (step v t) = ∏ e : Sym2 (Fin n), f e ^ mult v e := by
  rw [← Finset.prod_fiberwise' univ (step v) f]
  refine prod_congr rfl fun e _ => ?_
  rw [prod_const]
  unfold mult
  congr

section Omega
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : Sym2 (Fin n) → Ω → ℝ) (hXm : ∀ e, Measurable (X e))
  (hXs : ∀ e, P.map (X e) = P.map (fun ω => -X e ω)) (hXb : ∀ e, ∀ᵐ ω ∂P, |X e ω| ≤ 1)

include hXm hXb in
lemma walk_prod_int {L : ℕ} (v : Fin (L + 1) → Fin n) :
    Integrable (fun ω => ∏ t : Fin L, X (step v t) ω) P := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  have hall : ∀ᵐ ω ∂P, ∀ e, |X e ω| ≤ 1 := ae_all_iff.mpr hXb
  filter_upwards [hall] with ω h
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun t _ => h _)

include hXm in
lemma walk_integral (hXi : iIndepFun X P) {L : ℕ} (v : Fin (L + 1) → Fin n) :
    ∫ ω, ∏ t : Fin L, X (step v t) ω ∂P = ∏ e, ∫ ω, X e ω ^ mult v e ∂P := by
  have h : ∀ ω, ∏ t : Fin L, X (step v t) ω = ∏ e, (fun x : ℝ => x ^ mult v e) (X e ω) :=
    fun ω => prod_step_eq v (fun e => X e ω)
  simp_rw [h]
  exact hXi.integral_fun_prod_comp (f := fun e (x : ℝ) => x ^ mult v e)
    (fun e => (hXm e).aemeasurable) (fun e => (continuous_pow (mult v e)).aestronglyMeasurable)

omit [IsProbabilityMeasure P] in
include hXm hXs in
lemma walk_odd {L : ℕ} (v : Fin (L + 1) → Fin n) (hv : ¬ IsEven v) :
    ∏ e, ∫ ω, X e ω ^ mult v e ∂P = 0 := by
  obtain ⟨e, he⟩ : ∃ e, ¬ Even (mult v e) := by
    by_contra hc; push Not at hc; exact hv hc
  exact Finset.prod_eq_zero (mem_univ e)
    (sym_odd (hXm e) (hXs e) _ (Nat.not_even_iff_odd.mp he))

include hXm hXb in
lemma walk_even {L : ℕ} (v : Fin (L + 1) → Fin n) (hv : IsEven v) :
    ∏ e, ∫ ω, X e ω ^ mult v e ∂P ≤
      ∏ t ∈ univ.filter (fun t : Fin L => IsNew v t.succ), ∫ ω, X (step v t) ω ^ 2 ∂P := by
  set V : Sym2 (Fin n) → ℝ := fun e => ∫ ω, X e ω ^ 2 ∂P with hVdef
  have hV0 : ∀ e, 0 ≤ V e := fun e => integral_nonneg fun ω => sq_nonneg _
  have hV1 : ∀ e, V e ≤ 1 := fun e => bdd_sq_le (hXm e) (hXb e)
  set I := univ.image (step v) with hI
  set N := (univ.filter (fun t : Fin L => IsNew v t.succ)).image (step v) with hN
  have s1 : ∏ e, ∫ ω, X e ω ^ mult v e ∂P = ∏ e ∈ I, ∫ ω, X e ω ^ mult v e ∂P := by
    refine (Finset.prod_subset (subset_univ I) (fun e _ he => ?_)).symm
    have : mult v e = 0 := mult_eq_zero_of_not_mem v e (fun t ht => he (by
      rw [hI, mem_image]; exact ⟨t, mem_univ _, ht⟩))
    simp [this]
  have hmul : ∀ e ∈ I, ∃ m, 1 ≤ m ∧ mult v e = 2 * m := by
    intro e he
    rw [hI, mem_image] at he
    obtain ⟨t, _, rfl⟩ := he
    obtain ⟨m, hm⟩ := hv (step v t)
    have hpos : 0 < mult v (step v t) := by
      unfold mult
      exact card_pos.mpr ⟨t, by simp⟩
    exact ⟨m, by omega, by omega⟩
  have s2 : ∏ e ∈ I, ∫ ω, X e ω ^ mult v e ∂P ≤ ∏ e ∈ I, V e := by
    refine Finset.prod_le_prod (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨m, hm1, hm⟩ := hmul e he
      rw [hm]; exact (bdd_even (hXm e) (hXb e) m hm1).1
    · obtain ⟨m, hm1, hm⟩ := hmul e he
      rw [hm]; exact (bdd_even (hXm e) (hXb e) m hm1).2
  have hNI : N ⊆ I := by
    rw [hN, hI]; exact image_subset_image (filter_subset _ _)
  have s3 : ∏ e ∈ I, V e ≤ ∏ e ∈ N, V e := by
    rw [← Finset.prod_sdiff hNI]
    have h1 : ∏ e ∈ I \ N, V e ≤ 1 :=
      Finset.prod_le_one (fun e _ => hV0 e) (fun e _ => hV1 e)
    have h2 : 0 ≤ ∏ e ∈ N, V e := Finset.prod_nonneg fun e _ => hV0 e
    nlinarith
  have s4 : ∏ e ∈ N, V e = ∏ t ∈ univ.filter (fun t : Fin L => IsNew v t.succ), V (step v t) := by
    rw [hN]
    refine Finset.prod_image ?_
    intro x hx y hy h
    exact step_injOn_new v (by simpa using hx) (by simpa using hy) h
  rw [s1]
  calc _ ≤ _ := s2
    _ ≤ _ := s3
    _ = _ := s4

end Omega

section Gauss
variable {r : ℕ}

/-- Gaussian edge variables indexed by `Sym2`. -/
noncomputable def G (e : Sym2 (Fin r)) (g : {q : Fin r × Fin r // q.1 ≤ q.2} → ℝ) : ℝ :=
  g (Sym2.sortEquiv e)

local notation "γ" => (Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1)

lemma G_walk_eq {L : ℕ} (v : Fin (L + 1) → Fin r) (g : {q : Fin r × Fin r // q.1 ≤ q.2} → ℝ) :
    ∏ t : Fin L, G (step v t) g =
      ∏ q, (fun q x => x ^ mult v (Sym2.sortEquiv.symm q)) q (g q) := by
  rw [prod_step_eq v (fun e => G e g)]
  rw [← Equiv.prod_comp Sym2.sortEquiv]
  simp [G]

lemma G_walk_int {L : ℕ} (v : Fin (L + 1) → Fin r) :
    Integrable (fun g => ∏ t : Fin L, G (step v t) g) γ := by
  simp_rw [G_walk_eq]
  exact Integrable.fintype_prod (fun q => gauss_pow_int _)

lemma G_walk_integral {L : ℕ} (v : Fin (L + 1) → Fin r) :
    ∫ g, ∏ t : Fin L, G (step v t) g ∂γ = ∏ e, ∫ x, x ^ mult v e ∂(gaussianReal 0 1) := by
  simp_rw [G_walk_eq]
  refine (integral_fintype_prod_eq_prod (f := fun q (x : ℝ) => x ^ mult v (Sym2.sortEquiv.symm q))
    (μ := fun _ => gaussianReal 0 1)).trans ?_
  exact Equiv.prod_comp Sym2.sortEquiv.symm (fun e => ∫ x, x ^ mult v e ∂(gaussianReal 0 1))

lemma G_mom_nonneg {L : ℕ} (v : Fin (L + 1) → Fin r) :
    0 ≤ ∏ e, ∫ x, x ^ mult v e ∂(gaussianReal 0 1) :=
  Finset.prod_nonneg fun e _ => gauss_mom_nonneg _

lemma G_mom_even {L : ℕ} (v : Fin (L + 1) → Fin r) (hv : IsEven v) :
    1 ≤ ∏ e, ∫ x, x ^ mult v e ∂(gaussianReal 0 1) := by
  calc (1 : ℝ) = ∏ _e : Sym2 (Fin r), (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun e _ => by
      obtain ⟨m, hm⟩ := hv e
      rw [hm, ← two_mul]; exact gauss_even_ge m)

end Gauss


lemma sortEquiv_mk_val {m : ℕ} (a b : Fin m) :
    (Sym2.sortEquiv s(a, b) : Fin m × Fin m) = (min a b, max a b) := rfl

theorem main (n p r : ℕ) (hp : 1 ≤ p) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Fin n → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (Z i j)) (hsymm : ∀ i j ω, Z i j ω = Z j i ω)
    (hind : iIndepFun (fun q : {q : Fin n × Fin n // q.1 ≤ q.2} => Z q.1.1 q.1.2) P)
    (hsd : ∀ i j, P.map (Z i j) = P.map (fun ω => -Z i j ω))
    (hbd : ∀ i j, ∀ᵐ ω ∂P, |Z i j ω| ≤ 1)
    (hr : (⨆ i, ∑ j, ∫ ω, Z i j ω ^ 2 ∂P) + p ≤ r) :
    ∫ ω, ((Matrix.of fun i j => Z i j ω) ^ (2 * p)).trace ∂P ≤
      (n / r : ℝ) * ∫ g, ((Matrix.of fun i j : Fin r => g ⟨(min i j, max i j), min_le_max⟩) ^
          (2 * p)).trace ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) := by
  set X : Sym2 (Fin n) → Ω → ℝ := fun e => Z (Sym2.sortEquiv e).1.1 (Sym2.sortEquiv e).1.2
    with hXdef
  have hXmk : ∀ a b, X s(a, b) = Z a b := by
    intro a b
    simp only [hXdef, sortEquiv_mk_val]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; funext ω; exact hsymm b a ω
  have hXm : ∀ e, Measurable (X e) := fun e => hmeas _ _
  have hXi : iIndepFun X P := hind.precomp Sym2.sortEquiv.injective
  have hXs : ∀ e, P.map (X e) = P.map (fun ω => -X e ω) := fun e => hsd _ _
  have hXb : ∀ e, ∀ᵐ ω ∂P, |X e ω| ≤ 1 := fun e => hbd _ _
  -- the left-hand side as a sum over closed walks
  have hA : ∀ ω, ((Matrix.of fun i j => Z i j ω) ^ (2 * p)).trace =
      ∑ v : Fin (2 * p + 1) → Fin n, (if Closed v then ∏ t : Fin (2 * p), X (step v t) ω else 0) := by
    intro ω
    rw [trace_pow_walk]
    refine sum_congr rfl fun v _ => ?_
    split_ifs
    · refine prod_congr rfl fun t _ => ?_
      simp [step, hXmk]
    · rfl
  simp_rw [hA]
  rw [integral_finsetSum _ (fun v _ => by
    split_ifs
    · exact walk_prod_int X hXm hXb v
    · exact integrable_zero _ _ _)]
  set V : Sym2 (Fin n) → ℝ := fun e => ∫ ω, X e ω ^ 2 ∂P with hVdef
  set σ2 : ℝ := ⨆ i, ∑ j, ∫ ω, Z i j ω ^ 2 ∂P with hσ2
  have hLHS : ∑ v : Fin (2 * p + 1) → Fin n,
      ∫ ω, (if Closed v then ∏ t : Fin (2 * p), X (step v t) ω else 0) ∂P ≤
      ∑ v ∈ univ.filter (fun v : Fin (2 * p + 1) → Fin n => Closed v ∧ IsEven v),
        ∏ t ∈ univ.filter (fun t : Fin (2 * p) => IsNew v t.succ), V (step v t) := by
    rw [sum_filter]
    refine sum_le_sum fun v _ => ?_
    by_cases hc : Closed v
    · simp only [hc, if_true, true_and]
      rw [walk_integral X hXm hXi v]
      by_cases he : IsEven v
      · simp only [he, if_true]
        exact walk_even X hXm hXb v he
      · simp only [he, if_false]
        exact (walk_odd X hXm hXs v he).le
    · simp [hc]
  have hrow : ∀ a, ∑ b, V s(a, b) ≤ σ2 := by
    intro a
    have : ∑ b, V s(a, b) = ∑ j, ∫ ω, Z a j ω ^ 2 ∂P := by
      refine sum_congr rfl fun b _ => ?_
      simp only [hVdef, hXmk]
    rw [this]
    exact le_ciSup (f := fun i => ∑ j, ∫ ω, Z i j ω ^ 2 ∂P) (Set.finite_range _).bddAbove a
  have hcomb := comb_main n r p hp V (fun e => integral_nonneg fun ω => sq_nonneg _) σ2 hrow hr
  -- the Gaussian side
  have hY : ∀ g : {q : Fin r × Fin r // q.1 ≤ q.2} → ℝ,
      ((Matrix.of fun i j : Fin r => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p)).trace =
      ∑ w : Fin (2 * p + 1) → Fin r,
        (if Closed w then ∏ t : Fin (2 * p), G (step w t) g else 0) := by
    intro g
    rw [trace_pow_walk]
    refine sum_congr rfl fun w _ => ?_
    split_ifs
    · refine prod_congr rfl fun t _ => ?_
      simp only [step, G, Matrix.of_apply]
      congr 1
    · rfl
  have hRHS : ((univ.filter (fun w : Fin (2 * p + 1) → Fin r => Closed w ∧ IsEven w)).card : ℝ) ≤
      ∫ g, ((Matrix.of fun i j : Fin r => g ⟨(min i j, max i j), min_le_max⟩) ^
          (2 * p)).trace ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) := by
    simp_rw [hY]
    rw [integral_finsetSum _ (fun w _ => by
      split_ifs
      · exact G_walk_int w
      · exact integrable_zero _ _ _)]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun w _ => ?_
    by_cases hc : Closed w
    · simp only [hc, if_true, true_and]
      rw [G_walk_integral w]
      by_cases he : IsEven w
      · simp only [he, if_true, Nat.cast_one]; exact G_mom_even w he
      · simp only [he, if_false]; exact G_mom_nonneg w
    · simp [hc]
  have hnr : (0 : ℝ) ≤ n / r := by positivity
  calc _ ≤ _ := hLHS
    _ ≤ _ := hcomb
    _ ≤ _ := mul_le_mul_of_nonneg_left hRHS hnr

end BvH16.P21


open scoped Matrix
open MeasureTheory ProbabilityTheory

theorem solution (n p r : ℕ) (hp : 1 ≤ p) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Fin n → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (Z i j)) (hsymm : ∀ i j ω, Z i j ω = Z j i ω)
    (hind : iIndepFun (fun q : {q : Fin n × Fin n // q.1 ≤ q.2} => Z q.1.1 q.1.2) P)
    (hsd : ∀ i j, P.map (Z i j) = P.map (fun ω => -Z i j ω))
    (hbd : ∀ i j, ∀ᵐ ω ∂P, |Z i j ω| ≤ 1)
    (hr : (⨆ i, ∑ j, ∫ ω, Z i j ω ^ 2 ∂P) + p ≤ r) :
    ∫ ω, ((Matrix.of fun i j => Z i j ω) ^ (2 * p)).trace ∂P ≤
      (n / r : ℝ) * ∫ g, ((Matrix.of fun i j : Fin r => g ⟨(min i j, max i j), min_le_max⟩) ^
          (2 * p)).trace ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) :=
  BvH16.P21.main n p r hp P Z hmeas hsymm hind hsd hbd hr
