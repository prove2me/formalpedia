-- Prove2me | solution 1 for EqualPay.single_agent_grid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:47.867394+00:00
-- url     : https://prove2.me/submissions/9f7ac723-58ac-4439-bb34-baaedca75cc5

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false


open Finset

namespace E31
open EqualPay

variable {n m : ℕ}

lemma diminishing {f : Finset (Fin m) → ℝ} (hm : Monotone f) (hs : IsSubmodular f)
    {X Y : Finset (Fin m)} (h : X ⊆ Y) (D : Finset (Fin m)) :
    f (Y ∪ D) - f Y ≤ f (X ∪ D) - f X := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [union_insert, union_insert]
    by_cases hy : a ∈ Y ∪ D
    · rw [insert_eq_of_mem hy]
      exact ih.trans (sub_le_sub (hm (subset_insert a (X ∪ D))) le_rfl)
    · linarith [hs _ _ a (union_subset_union h (Subset.refl D)) hy]

lemma f_nonneg (I : Instance n m) (hI : I.IsValid) (T : Finset (Fin m)) : 0 ≤ I.f T := by
  simpa only [hI.1.2.2] using hI.1.2.1 (empty_subset T)

lemma subadd (I : Instance n m) (hI : I.IsValid) (hs : IsSubmodular I.f) (A B : Finset (Fin m)) :
    I.f (A ∪ B) ≤ I.f A + I.f B := by
  have := diminishing hI.1.2.1 hs (empty_subset A) B
  rw [empty_union, hI.1.2.2] at this
  linarith

lemma cost_nonneg (I : Instance n m) (hI : I.IsValid) (D : Finset (Fin m)) : 0 ≤ I.cost D :=
  sum_nonneg (fun j _ => hI.1.1 j)

lemma cost_empty (I : Instance n m) : I.cost ∅ = 0 := by simp [Instance.cost]

lemma cost_union (I : Instance n m) {A B : Finset (Fin m)} (h : Disjoint A B) :
    I.cost (A ∪ B) = I.cost A + I.cost B := sum_union h

lemma cost_mono (I : Instance n m) (hI : I.IsValid) {A B : Finset (Fin m)} (h : A ⊆ B) :
    I.cost A ≤ I.cost B :=
  sum_le_sum_of_subset_of_nonneg h (fun j _ _ => hI.1.1 j)

lemma rest_union_part (I : Instance n m) (S : Finset (Fin m)) (i : Fin n) :
    I.rest S i ∪ I.part S i = S := by
  ext j; simp [Instance.rest, Instance.part]; tauto

lemma disj_rest_part (I : Instance n m) (S : Finset (Fin m)) (i : Fin n) :
    Disjoint (I.rest S i) (I.part S i) := by
  rw [disjoint_left]; intro j h1 h2
  exact (mem_filter.mp h1).2 (mem_filter.mp h2).2

/-- `A_0`: all zero-cost actions. -/
noncomputable def zeroSet (I : Instance n m) : Finset (Fin m) := univ.filter fun j => I.c j = 0

lemma subset_zeroSet (I : Instance n m) (hI : I.IsValid) {D : Finset (Fin m)} (h : I.cost D ≤ 0) :
    D ⊆ zeroSet I := by
  intro j hj
  have hz : I.cost D = 0 := le_antisymm h (cost_nonneg I hI D)
  have := (sum_eq_zero_iff_of_nonneg (fun a _ => hI.1.1 a)).mp hz j hj
  simp [zeroSet, this]

/-- `Y` is a best response of agent `i` *in isolation* (all other agents take `∅`) to the share `β`. -/
def IsoBR (I : Instance n m) (i : Fin n) (β : ℝ) (Y : Finset (Fin m)) : Prop :=
  Y ⊆ I.actions i ∧ ∀ D ⊆ I.actions i, β * I.f D - I.cost D ≤ β * I.f Y - I.cost Y

lemma isoBR_exists (I : Instance n m) (i : Fin n) (β : ℝ) : ∃ Y, IsoBR I i β Y := by
  obtain ⟨Y, hY, hmax⟩ := (I.actions i).powerset.exists_max_image
    (fun D => β * I.f D - I.cost D) ⟨∅, empty_mem_powerset _⟩
  exact ⟨Y, mem_powerset.mp hY, fun D hD => hmax D (mem_powerset.mpr hD)⟩

lemma isoBR_IR (I : Instance n m) (hI : I.IsValid) {i : Fin n} {β : ℝ} {Y : Finset (Fin m)}
    (h : IsoBR I i β Y) : I.cost Y ≤ β * I.f Y := by
  have := h.2 ∅ (empty_subset _)
  rw [hI.1.2.2, cost_empty] at this
  linarith

lemma isoBR_mono (I : Instance n m) {i : Fin n} {β β' : ℝ} {Y Y' : Finset (Fin m)}
    (h : IsoBR I i β Y) (h' : IsoBR I i β' Y') (hlt : β < β') : I.f Y ≤ I.f Y' := by
  have h1 := h.2 Y' h'.1
  have h2 := h'.2 Y h.1
  by_contra hc
  have hc := lt_of_not_ge hc
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hc)]

lemma alphaEq_single_self (β : ℝ) (i : Fin n) : alphaEq β {i} i = β := by simp [alphaEq]

lemma alphaEq_single_ne (β : ℝ) {i i' : Fin n} (h : i' ≠ i) : alphaEq β {i} i' = 0 := by
  simp [alphaEq, h]

/-- An isolated best response, with every other agent idle, is an equilibrium of the single-agent
contract `β·e_i`. -/
lemma isoBR_NE (I : Instance n m) (hI : I.IsValid) {i : Fin n} {β : ℝ} {Y : Finset (Fin m)}
    (h : IsoBR I i β Y) : I.IsNE (alphaEq β {i}) Y := by
  intro i' D hD
  have hown : ∀ j ∈ Y, I.owner j = i := fun j hj => (mem_filter.mp (h.1 hj)).2
  by_cases hi : i' = i
  · subst hi
    have hr : I.rest Y i' = ∅ := by
      ext j; simp only [Instance.rest, mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact hown j
    have hp : I.part Y i' = Y := by
      ext j; simp only [Instance.part, mem_filter, and_iff_left_iff_imp]; exact hown j
    rw [hr, hp, empty_union, alphaEq_single_self]
    exact h.2 D hD
  · have hp : I.part Y i' = ∅ := by
      ext j; simp only [Instance.part, mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hj he; exact hi (he ▸ (hown j hj))
    rw [hp, alphaEq_single_ne β hi, cost_empty]
    have := cost_nonneg I hI D
    linarith

/-- Equal-pay contracts with a positive share have an equilibrium (a maximizer of the potential
`t·f(X) − c(X)` over `X ⊆ T|G`). -/
lemma eq_NE_exists (I : Instance n m) (hI : I.IsValid) (t : ℝ) (G : Finset (Fin n)) :
    ∃ S, I.IsNE (alphaEq t G) S := by
  obtain ⟨X, hX, hmax⟩ := (I.fullProfile G).powerset.exists_max_image
    (fun D => t * I.f D - I.cost D) ⟨∅, empty_mem_powerset _⟩
  have hXG : ∀ j ∈ X, I.owner j ∈ G := fun j hj =>
    (mem_filter.mp ((mem_powerset.mp hX) hj)).2
  refine ⟨X, fun i D hD => ?_⟩
  by_cases hi : i ∈ G
  · have hsub : I.rest X i ∪ D ∈ (I.fullProfile G).powerset := by
      rw [mem_powerset]
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact mem_filter.mpr ⟨mem_univ _, hXG j (mem_filter.mp hj).1⟩
      · have := (mem_filter.mp (hD hj)).2
        exact mem_filter.mpr ⟨mem_univ _, this ▸ hi⟩
    have h1 := hmax _ hsub
    have hd : Disjoint (I.rest X i) D := by
      rw [disjoint_left]; intro j h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp (hD h2)).2
    have hc1 := cost_union I hd
    have hc2 := cost_union I (disj_rest_part I X i)
    rw [rest_union_part] at hc2
    simp only [alphaEq, hi, if_true]
    linarith
  · have hp : I.part X i = ∅ := by
      ext j; simp only [Instance.part, mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hj he; exact hi (he ▸ hXG j hj)
    simp only [alphaEq, hi, if_false, zero_mul, hp, cost_empty]
    have := cost_nonneg I hI D
    linarith

end E31



open Finset

namespace E31
open EqualPay

variable {n m : ℕ}

/-- One step of the upper-envelope walk: from a best response `Y0` at `α0`, the welfare gain up to `α = 1`
is at most `(r+1)` times the best principal profit over isolated best-response pairs, where `r` bounds the
number of bundles with a larger reward. -/
lemma env_aux (I : Instance n m) (hI : I.IsValid) (i : Fin n) :
    ∀ r : ℕ, ∀ (α0 : ℝ) (Y0 : Finset (Fin m)), 0 ≤ α0 → α0 ≤ 1 → IsoBR I i α0 Y0 →
      ((I.actions i).powerset.filter (fun D => I.f Y0 < I.f D)).card ≤ r →
      ∃ β Y, 0 ≤ β ∧ β ≤ 1 ∧ IsoBR I i β Y ∧
        ∀ D ⊆ I.actions i, I.f D - I.cost D - (α0 * I.f Y0 - I.cost Y0) ≤
          ((r : ℝ) + 1) * ((1 - β) * I.f Y) := by
  intro r
  induction r with
  | zero =>
    intro α0 Y0 h0 h1 hY hc
    refine ⟨α0, Y0, h0, h1, hY, fun D hD => ?_⟩
    have hle : I.f D ≤ I.f Y0 := by
      by_contra hlt
      have hmem : D ∈ (I.actions i).powerset.filter (fun D => I.f Y0 < I.f D) :=
        mem_filter.mpr ⟨mem_powerset.mpr hD, lt_of_not_ge hlt⟩
      have := card_pos.mpr ⟨D, hmem⟩
      omega
    have hb := hY.2 D hD
    have := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr h1)
    push_cast
    linarith
  | succ r ih =>
    intro α0 Y0 h0 h1 hY hc
    have hfY0 := f_nonneg I hI Y0
    have hP0 : 0 ≤ (1 - α0) * I.f Y0 := mul_nonneg (sub_nonneg.mpr h1) hfY0
    set U := (I.actions i).powerset.filter (fun D => I.f Y0 < I.f D) with hU
    by_cases hstay : ∀ D ∈ U, I.f D - I.cost D ≤ I.f Y0 - I.cost Y0
    · refine ⟨α0, Y0, h0, h1, hY, fun D hD => ?_⟩
      have hDle : I.f D - I.cost D ≤ I.f Y0 - I.cost Y0 := by
        by_cases hlt : I.f Y0 < I.f D
        · exact hstay D (mem_filter.mpr ⟨mem_powerset.mpr hD, hlt⟩)
        · have hb := hY.2 D hD
          have := mul_le_mul_of_nonneg_left (le_of_not_gt hlt) (sub_nonneg.mpr h1)
          linarith
      have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      nlinarith
    push Not at hstay
    obtain ⟨Db, hDbU, hDb⟩ := hstay
    have hUne : U.Nonempty := ⟨Db, hDbU⟩
    let ρ : Finset (Fin m) → ℝ := fun D => (I.cost D - I.cost Y0) / (I.f D - I.f Y0)
    obtain ⟨D1, hD1U, hmin⟩ := U.exists_min_image ρ hUne
    have hD1 := mem_filter.mp hD1U
    have hD1E : D1 ⊆ I.actions i := mem_powerset.mp hD1.1
    have hgap : 0 < I.f D1 - I.f Y0 := sub_pos.mpr hD1.2
    set α1 := ρ D1 with hα1
    have hα1eq : I.cost D1 - I.cost Y0 = α1 * (I.f D1 - I.f Y0) := by
      rw [hα1]; simp only [ρ]; field_simp
    -- `ρ D ≥ α1` translates into "D is no better than Y0 at α1" for every D ∈ U
    have hρ : ∀ D ∈ U, α1 * I.f D - I.cost D ≤ α1 * I.f Y0 - I.cost Y0 := by
      intro D hD
      have hDm := mem_filter.mp hD
      have hg : 0 < I.f D - I.f Y0 := sub_pos.mpr hDm.2
      have := hmin D hD
      simp only [ρ] at this
      rw [le_div_iff₀ hg] at this
      linarith
    have hα0 : α0 ≤ α1 := by
      have hb := hY.2 D1 hD1E
      rw [hα1]; simp only [ρ]
      rw [le_div_iff₀ hgap]
      linarith
    have hα1' : α1 < 1 := by
      have hDbm := mem_filter.mp hDbU
      have hg : 0 < I.f Db - I.f Y0 := sub_pos.mpr hDbm.2
      have := hmin Db hDbU
      have hr : ρ Db < 1 := by
        simp only [ρ]; rw [div_lt_one hg]; linarith
      linarith
    have hY0α1 : IsoBR I i α1 Y0 := by
      refine ⟨hY.1, fun D hD => ?_⟩
      by_cases hlt : I.f Y0 < I.f D
      · exact hρ D (mem_filter.mpr ⟨mem_powerset.mpr hD, hlt⟩)
      · have hb := hY.2 D hD
        have := mul_le_mul_of_nonneg_left (le_of_not_gt hlt) (sub_nonneg.mpr hα0)
        linarith
    have hD1α1 : IsoBR I i α1 D1 := by
      refine ⟨hD1E, fun D hD => ?_⟩
      have := hY0α1.2 D hD
      linarith
    have hcard : ((I.actions i).powerset.filter (fun D => I.f D1 < I.f D)).card ≤ r := by
      have hsub : (I.actions i).powerset.filter (fun D => I.f D1 < I.f D) ⊆ U.erase D1 := by
        intro D hD
        have hDm := mem_filter.mp hD
        refine mem_erase.mpr ⟨fun he => ?_, mem_filter.mpr ⟨hDm.1, lt_trans hD1.2 hDm.2⟩⟩
        rw [he] at hDm; exact lt_irrefl _ hDm.2
      have := card_le_card hsub
      rw [card_erase_of_mem hD1U] at this
      omega
    obtain ⟨β, Y, hβ0, hβ1, hYb, hbound⟩ := ih α1 D1 (h0.trans hα0) hα1'.le hD1α1 hcard
    have hfY := f_nonneg I hI Y
    have hP : 0 ≤ (1 - β) * I.f Y := mul_nonneg (sub_nonneg.mpr hβ1) hfY
    have hstep : (α1 * I.f D1 - I.cost D1) - (α0 * I.f Y0 - I.cost Y0) ≤ (1 - α0) * I.f Y0 := by
      have : (α1 - α0) * I.f Y0 ≤ (1 - α0) * I.f Y0 :=
        mul_le_mul_of_nonneg_right (by linarith) hfY0
      linarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    by_cases hcmp : (1 - α0) * I.f Y0 ≤ (1 - β) * I.f Y
    · refine ⟨β, Y, hβ0, hβ1, hYb, fun D hD => ?_⟩
      have := hbound D hD
      push_cast
      nlinarith
    · refine ⟨α0, Y0, h0, h1, hY, fun D hD => ?_⟩
      have := hbound D hD
      have h2 : ((r : ℝ) + 1) * ((1 - β) * I.f Y) ≤ ((r : ℝ) + 1) * ((1 - α0) * I.f Y0) :=
        mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hcmp)) (by linarith)
      push_cast
      nlinarith

/-- **Envelope bound** (the single-agent welfare/profit gap, cf. [DEFK25b, Observation 4.3]): some isolated
best-response pair `(β, Y)` with `β ∈ [0,1]` has principal profit at least `W/(2^{|T_i|}+1)`, where `W` is the
best welfare `max_{D ⊆ T_i} f(D) − c(D)`. -/
lemma envelope (I : Instance n m) (hI : I.IsValid) (i : Fin n) :
    ∃ β Y, 0 ≤ β ∧ β ≤ 1 ∧ IsoBR I i β Y ∧
      ∀ D ⊆ I.actions i, I.f D - I.cost D ≤ ((2 : ℝ) ^ (I.actions i).card + 1) * ((1 - β) * I.f Y) := by
  have h0 : IsoBR I i 0 ∅ := ⟨empty_subset _, fun D _ => by
    rw [cost_empty]; have := cost_nonneg I hI D; linarith⟩
  have hc : ((I.actions i).powerset.filter (fun D => I.f ∅ < I.f D)).card ≤ 2 ^ (I.actions i).card := by
    calc _ ≤ (I.actions i).powerset.card := card_filter_le _ _
      _ = _ := card_powerset _
  obtain ⟨β, Y, hβ0, hβ1, hY, hb⟩ := env_aux I hI i _ 0 ∅ le_rfl zero_le_one h0 hc
  refine ⟨β, Y, hβ0, hβ1, hY, fun D hD => ?_⟩
  have := hb D hD
  rw [hI.1.2.2, cost_empty] at this
  push_cast at this
  linarith

/-- Every bundle with positive cost has an action of maximal (and positive) cost. -/
lemma exists_max_cost (I : Instance n m) (hI : I.IsValid) {Y : Finset (Fin m)} (h : 0 < I.cost Y) :
    ∃ j ∈ Y, 0 < I.c j ∧ ∀ a ∈ Y, I.c a ≤ I.c j := by
  have hne : Y.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty] at he; rw [he, cost_empty] at h; exact lt_irrefl _ h
  obtain ⟨j, hj, hmax⟩ := Y.exists_max_image I.c hne
  refine ⟨j, hj, ?_, hmax⟩
  by_contra hle
  have : I.cost Y ≤ 0 := sum_nonpos (fun a ha => (hmax a ha).trans (le_of_not_gt hle))
  linarith

lemma cost_le_card_mul (I : Instance n m) {Y E : Finset (Fin m)} (hYE : Y ⊆ E) (hI : I.IsValid) {j : Fin m}
    (hmax : ∀ a ∈ Y, I.c a ≤ I.c j) : I.cost Y ≤ E.card * I.c j := by
  have h1 : I.cost Y ≤ Y.card * I.c j := by
    unfold Instance.cost
    calc ∑ a ∈ Y, I.c a ≤ ∑ _a ∈ Y, I.c j := sum_le_sum hmax
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcj : 0 ≤ I.c j := hI.1.1 j
  have h2 : (Y.card : ℝ) ≤ E.card := by exact_mod_cast card_le_card hYE
  nlinarith

section grid

variable (I : Instance n m) (hI : I.IsValid) (i : Fin n) (W : ℝ) (K : ℕ)
  (Yg : Fin m → ℕ → Finset (Fin m)) (L : ℝ)

include hI

/-- The in-range case of the grid argument: if the share `β` of a best-response pair is not too close to `1`,
a grid point `α_{j,k} = 1 − W/((c_j + W) 2^k) > β` (with `j` the costliest action of `Y`) loses at most half. -/
lemma grid_inrange (hW : ∀ D ⊆ I.actions i, I.f D - I.cost D ≤ W) (hWpos : 0 < W)
    (hYg : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K,
      IsoBR I i (1 - W / ((I.c j + W) * 2 ^ k)) (Yg j k))
    (hL : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K, W / ((I.c j + W) * 2 ^ k) * I.f (Yg j k) ≤ L)
    {β : ℝ} {Y : Finset (Fin m)} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hY : IsoBR I i β Y)
    {j : Fin m} (hjY : j ∈ Y) (hcj : 0 < I.c j) (hmax : ∀ a ∈ Y, I.c a ≤ I.c j)
    (hrange : W / ((I.c j + W) * 2 ^ K) < 1 - β) :
    (1 - β) * I.f Y ≤ 2 * L := by
  have hjE : j ∈ I.actions i := hY.1 hjY
  set a := W / (I.c j + W) with ha
  have hcw : 0 < I.c j + W := by linarith
  have hIR := isoBR_IR I hI hY
  have hWY := hW Y hY.1
  have hcY : I.c j ≤ I.cost Y := single_le_sum (fun a _ => hI.1.1 a) hjY
  -- `1 − β ≤ a`
  have hle_a : 1 - β ≤ a := by
    rw [ha, le_div_iff₀ hcw]
    nlinarith [mul_le_mul_of_nonneg_left hcY (sub_nonneg.mpr hβ1)]
  have hgrid (k : ℕ) : W / ((I.c j + W) * 2 ^ k) = a / 2 ^ k := by rw [ha, div_div]
  have hex : ∃ k, a / 2 ^ k < 1 - β := ⟨K, by rw [← hgrid]; exact hrange⟩
  classical
  let k := Nat.find hex
  have hk : a / 2 ^ k < 1 - β := Nat.find_spec hex
  have hkK : k ≤ K := Nat.find_min' hex (by rw [← hgrid]; exact hrange)
  have hk0 : k ≠ 0 := by
    intro h0
    have : a / 2 ^ k < 1 - β := hk
    rw [h0, pow_zero, div_one] at this
    linarith
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hnot : ¬ (a / 2 ^ k' < 1 - β) := Nat.find_min hex (by omega)
  have hhalf : (1 - β) / 2 ≤ a / 2 ^ k := by
    rw [hk', pow_succ, ← div_div]
    linarith [le_of_not_gt hnot]
  have hYk := hYg j hjE hcj k hkK
  rw [hgrid] at hYk
  have hlt : β < 1 - a / 2 ^ k := by linarith
  have hmono := isoBR_mono I hY hYk hlt
  have hLk := hL j hjE hcj k hkK
  rw [hgrid] at hLk
  have hfY := f_nonneg I hI Y
  nlinarith [mul_le_mul_of_nonneg_left hmono (show 0 ≤ (1 - β) / 2 by linarith),
    mul_le_mul_of_nonneg_right hhalf (f_nonneg I hI (Yg j k))]

/-- **Grid lemma** (DEFK25b, Algorithm 4 with `ε = 1/2`, adapted): if `L` dominates the reward of all
zero-cost actions and the profit of every grid candidate, then `L` is at least half the principal profit of every
isolated best-response pair of agent `i`. -/
lemma grid (hW : ∀ D ⊆ I.actions i, I.f D - I.cost D ≤ W) (hW0 : 0 ≤ W)
    (hWD : ∃ D ⊆ I.actions i, I.f D - I.cost D = W)
    (hK : ((2 : ℝ) ^ (I.actions i).card + 1) * (I.actions i).card < 2 ^ K)
    (hYg : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K,
      IsoBR I i (1 - W / ((I.c j + W) * 2 ^ k)) (Yg j k))
    (hLZ : I.f (zeroSet I) ≤ L)
    (hL : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K, W / ((I.c j + W) * 2 ^ k) * I.f (Yg j k) ≤ L)
    {β : ℝ} {Y : Finset (Fin m)} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hY : IsoBR I i β Y) :
    (1 - β) * I.f Y ≤ 2 * L := by
  have hL0 : 0 ≤ L := (f_nonneg I hI _).trans hLZ
  have hIR := isoBR_IR I hI hY
  have hfY := f_nonneg I hI Y
  have hWY := hW Y hY.1
  -- zero-cost bundles are dominated by the zero contract
  have hzero : ∀ {β' : ℝ} {Y' : Finset (Fin m)}, 0 ≤ β' → I.cost Y' ≤ 0 → (1 - β') * I.f Y' ≤ L := by
    intro β' Y' hb hc
    have := hI.1.2.1 (subset_zeroSet I hI hc)
    have hf := f_nonneg I hI Y'
    nlinarith
  rcases eq_or_lt_of_le hW0 with hWz | hWpos
  · rw [← hWz] at hWY; nlinarith
  by_cases hcY : I.cost Y ≤ 0
  · linarith [hzero hβ0 hcY]
  obtain ⟨j, hjY, hcj, hmax⟩ := exists_max_cost I hI (lt_of_not_ge hcY)
  have hjE : j ∈ I.actions i := hY.1 hjY
  by_cases hrange : W / ((I.c j + W) * 2 ^ K) < 1 - β
  · exact grid_inrange I hI i W K Yg L hW hWpos hYg hL hβ0 hβ1 hY hjY hcj hmax hrange
  -- out of range: the profit of `(β, Y)` is tiny compared to `W`
  have hrange' : 1 - β ≤ W / ((I.c j + W) * 2 ^ K) := le_of_not_gt hrange
  set E := I.actions i
  have hE1 : (1 : ℝ) ≤ E.card := by exact_mod_cast card_pos.mpr ⟨j, hjE⟩
  have hcw : 0 < I.c j + W := by linarith
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have hcYE := cost_le_card_mul I hY.1 hI hmax
  have hsmall : (1 - β) * I.f Y ≤ E.card * W / 2 ^ K := by
    have h1 : (1 - β) * I.f Y ≤ W / ((I.c j + W) * 2 ^ K) * (I.cost Y + W) :=
      mul_le_mul hrange' (by linarith) hfY (by positivity)
    have h2 : W / ((I.c j + W) * 2 ^ K) * (I.cost Y + W) ≤ E.card * W / 2 ^ K := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h2K]
      have : I.cost Y + W ≤ E.card * (I.c j + W) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ W * 2 ^ K by positivity)]
    linarith
  -- the envelope pair
  obtain ⟨β', Y', hb0, hb1, hY', henv⟩ := envelope I hI i
  obtain ⟨DW, hDW, hDWeq⟩ := hWD
  have hWenv := henv DW hDW
  rw [hDWeq] at hWenv
  set N := (2 : ℝ) ^ E.card + 1
  have hNpos : 0 < N := by positivity
  have hfY' := f_nonneg I hI Y'
  have hP'pos : 0 < (1 - β') * I.f Y' := by
    by_contra hc; have := le_of_not_gt hc; nlinarith
  have hfinal : E.card * W / 2 ^ K ≤ (1 - β') * I.f Y' := by
    rw [div_le_iff₀ h2K]
    have : (E.card : ℝ) * W ≤ E.card * (N * ((1 - β') * I.f Y')) :=
      mul_le_mul_of_nonneg_left hWenv (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hK.le hP'pos.le]
  by_cases hcY' : I.cost Y' ≤ 0
  · linarith [hzero hb0 hcY']
  obtain ⟨j', hjY', hcj', hmax'⟩ := exists_max_cost I hI (lt_of_not_ge hcY')
  have hcw' : 0 < I.c j' + W := by linarith
  have h1b : 0 < 1 - β' := by
    by_contra hc; have := le_of_not_gt hc; nlinarith
  have hcYE' := cost_le_card_mul I hY'.1 hI hmax'
  have hWY' := hW Y' hY'.1
  have hrange2 : W / ((I.c j' + W) * 2 ^ K) < 1 - β' := by
    rw [div_lt_iff₀ (by positivity)]
    -- `W ≤ N (1-β') f(Y') ≤ N (1-β') (c(Y') + W) ≤ N (1-β') |E| (c_{j'} + W)`
    have h3 : I.f Y' ≤ E.card * (I.c j' + W) := by nlinarith
    have h4 : W ≤ N * (1 - β') * (E.card * (I.c j' + W)) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ N * (1 - β') by positivity)]
    have h5 : N * E.card < 2 ^ K := hK
    nlinarith [mul_lt_mul_of_pos_right h5 (show 0 < (1 - β') * (I.c j' + W) by positivity)]
  have := grid_inrange I hI i W K Yg L hW hWpos hYg hL hb0 hb1 hY' hjY' hcj' hmax' hrange2
  linarith

end grid

end E31


open EqualPay in
theorem solution {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (i : Fin n) (W : ℝ) (K : ℕ)
    (hW : ∀ D ⊆ I.actions i, I.f D - I.cost D ≤ W) (hW0 : 0 ≤ W)
    (hWD : ∃ D ⊆ I.actions i, I.f D - I.cost D = W)
    (hK : ((2 : ℝ) ^ (I.actions i).card + 1) * (I.actions i).card < 2 ^ K)
    (Yg : Fin m → ℕ → Finset (Fin m))
    (hYg : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K, Yg j k ⊆ I.actions i ∧
      ∀ D ⊆ I.actions i, (1 - W / ((I.c j + W) * 2 ^ k)) * I.f D - I.cost D ≤
        (1 - W / ((I.c j + W) * 2 ^ k)) * I.f (Yg j k) - I.cost (Yg j k))
    (L : ℝ) (hLZ : I.f (Finset.univ.filter fun j => I.c j = 0) ≤ L)
    (hL : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K, W / ((I.c j + W) * 2 ^ k) * I.f (Yg j k) ≤ L)
    (β : ℝ) (Y : Finset (Fin m)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hYA : Y ⊆ I.actions i)
    (hY : ∀ D ⊆ I.actions i, β * I.f D - I.cost D ≤ β * I.f Y - I.cost Y) :
    (1 - β) * I.f Y ≤ 2 * L :=
  E31.grid I hI i W K Yg L hW hW0 hWD hK hYg hLZ hL hβ0 hβ1 ⟨hYA, hY⟩
