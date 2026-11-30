-- Prove2me | solution 1 for Hall.fractional_supply_demand
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:28:41.082307+00:00
-- url     : https://prove2.me/submissions/5c5359ed-f8af-454e-965b-4483c8490472

import Mathlib

open Classical

namespace FH

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem approx (Γ : X → Y → Prop) (K : ℕ) (hK : 0 < K) (b : Y → ℝ) (b0 : ∀ y, 0 ≤ b y)
    (hall : ∀ F : Finset X, (F.card : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), b y) :
    ∃ c : X → Y → ℝ, (∀ x y, c x y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x y, ¬ Γ x y → c x y = 0) ∧
      (∀ x, ∑ y, c x y = 1) ∧ (∀ y, ∑ x, c x y ≤ b y + 1 / K) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  let a : Y → ℕ := fun y => ⌈(K : ℝ) * b y⌉₊
  let X' := X × Fin K
  let Y' := Σ y : Y, Fin (a y)
  let t : X' → Finset Y' := fun x => Finset.univ.filter (fun y => Γ x.1 y.1)
  have hcond : ∀ s : Finset X', s.card ≤ (s.biUnion t).card := by
    intro s
    let F : Finset X := s.image (fun x => x.1)
    have h1 : s.card ≤ K * F.card := by
      have := Finset.card_le_mul_card_image (f := fun x : X' => x.1) s K (by
        intro f _
        calc (s.filter (fun x : X' => x.1 = f)).card
            ≤ (Finset.univ : Finset (Fin K)).card := by
              apply Finset.card_le_card_of_injOn (fun x => x.2)
              · intro x _; exact Finset.mem_coe.2 (Finset.mem_univ _)
              · intro x hx y hy hxy
                simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
                exact Prod.ext (hx.2.trans hy.2.symm) hxy
          _ = K := by simp)
      exact this
    have h2 : s.biUnion t = Finset.univ.filter (fun y : Y' => ∃ x ∈ F, Γ x y.1) := by
      ext y
      simp only [Finset.mem_biUnion, t, Finset.mem_filter, Finset.mem_univ, true_and, F,
        Finset.mem_image]
      constructor
      · rintro ⟨x, hx, h⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, h⟩
      · rintro ⟨f, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, h⟩
    have h3 : (Finset.univ.filter (fun y : Y' => ∃ x ∈ F, Γ x y.1)).card =
        ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), a y := by
      have : (Finset.univ.filter (fun y : Y' => ∃ x ∈ F, Γ x y.1)) =
          (Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y)).sigma (fun y => Finset.univ) := by
        ext ⟨y, i⟩
        rw [Finset.mem_sigma]; simp
      rw [this, Finset.card_sigma]
      simp
    have h4 : K * F.card ≤ ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), a y := by
      have hF := hall F
      have : ((K * F.card : ℕ) : ℝ) ≤
          ((∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), a y : ℕ) : ℝ) := by
        push_cast
        calc (K : ℝ) * F.card ≤ K * ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), b y :=
              mul_le_mul_of_nonneg_left hF hKr.le
          _ = ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), (K : ℝ) * b y := by
              rw [Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum (fun y _ => Nat.le_ceil _)
      exact_mod_cast this
    rw [h2, h3]
    exact h1.trans h4
  obtain ⟨φ, hφinj, hφmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hcond
  have hφ : ∀ x, Γ x.1 (φ x).1 := by
    intro x; have := hφmem x; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  let cnt : X → Y → ℕ := fun x y => (Finset.univ.filter (fun i : Fin K => (φ (x, i)).1 = y)).card
  have hcntK : ∀ x y, cnt x y ≤ K := by
    intro x y
    calc cnt x y ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K := by simp
  have hz : ∀ x y, ¬ Γ x y → cnt x y = 0 := by
    intro x y hxy
    apply Finset.card_eq_zero.2
    apply Finset.filter_eq_empty_iff.2
    intro i _ hi
    apply hxy; rw [← hi]; exact hφ (x, i)
  refine ⟨fun x y => (cnt x y : ℝ) / K, fun x y => ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩
  · rw [div_le_one hKr]; exact_mod_cast hcntK x y
  · intro x y hxy; simp [hz x y hxy]
  · intro x
    rw [← Finset.sum_div]
    have hs : ∑ y, cnt x y = K := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    rw [show (∑ y, (cnt x y : ℝ)) = ((∑ y, cnt x y : ℕ) : ℝ) by push_cast; rfl, hs]
    field_simp
  · intro y
    rw [← Finset.sum_div]
    have hs : ∑ x, cnt x y ≤ a y := by
      have h1 : ∑ x, cnt x y = (Finset.univ.filter (fun x : X' => (φ x).1 = y)).card := by
        simp only [cnt, Finset.card_filter]
        rw [Fintype.sum_prod_type]
      rw [h1]
      have h2 : (Finset.univ.filter (fun x : X' => (φ x).1 = y)).card ≤
          (Finset.univ.filter (fun y' : Y' => y'.1 = y)).card := by
        apply Finset.card_le_card_of_injOn φ
        · intro x hx
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
          exact hx
        · intro x _ x' _ hxx; exact hφinj hxx
      refine h2.trans (le_of_eq ?_)
      have : (Finset.univ.filter (fun y' : Y' => y'.1 = y)) =
          ({y} : Finset Y).sigma (fun y => Finset.univ) := by
        ext ⟨y', i⟩; rw [Finset.mem_sigma]; simp
      rw [this, Finset.card_sigma]; simp
    have hae : (a y : ℝ) < K * b y + 1 := Nat.ceil_lt_add_one (by have := b0 y; positivity)
    have hsr : (∑ x, (cnt x y : ℝ)) ≤ a y := by
      rw [show (∑ x, (cnt x y : ℝ)) = ((∑ x, cnt x y : ℕ) : ℝ) by push_cast; rfl]
      exact_mod_cast hs
    rw [div_le_iff₀ hKr]
    have : (b y + 1 / K) * K = K * b y + 1 := by field_simp
    rw [this]; linarith

theorem main (Γ : X → Y → Prop) (b : Y → ℝ) (b0 : ∀ y, 0 ≤ b y)
    (htot : ∑ y, b y = Fintype.card X)
    (hall : ∀ F : Finset X, (F.card : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), b y) :
    ∃ c : X → Y → ℝ, (∀ x y, 0 ≤ c x y) ∧ (∀ x y, ¬ Γ x y → c x y = 0) ∧
      (∀ x, ∑ y, c x y = 1) ∧ (∀ y, ∑ x, c x y = b y) := by
  choose c hc using fun k : ℕ => approx Γ (k + 1) (Nat.succ_pos k) b b0 hall
  let s : Set (X → Y → ℝ) := Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1))
  have hs : IsCompact s := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hmem : ∀ k, c k ∈ s := by
    intro k
    simp only [s, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact fun x y => (hc k).1 x y
  obtain ⟨c0, hc0s, φ, hφ, hlim⟩ := hs.tendsto_subseq hmem
  have hcoord : ∀ x y, Filter.Tendsto (fun k => c (φ k) x y) Filter.atTop (nhds (c0 x y)) :=
    fun x y => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim x) y
  have hc0 : ∀ x y, c0 x y ∈ Set.Icc (0 : ℝ) 1 := by
    have := hc0s
    simp only [s, Set.mem_pi, Set.mem_univ, forall_true_left] at this
    exact this
  have hsupp : ∀ x y, ¬ Γ x y → c0 x y = 0 := by
    intro x y hxy
    have h1 := hcoord x y
    have h2 : (fun k => c (φ k) x y) = fun _ => (0 : ℝ) := funext fun k => (hc (φ k)).2.1 x y hxy
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hrow : ∀ x, ∑ y, c0 x y = 1 := by
    intro x
    have h1 := tendsto_finset_sum (Finset.univ : Finset Y) (fun y _ => hcoord x y)
    have h2 : (fun k => ∑ y, c (φ k) x y) = fun _ => (1 : ℝ) := funext fun k => (hc (φ k)).2.2.1 x
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hcol : ∀ y, ∑ x, c0 x y ≤ b y := by
    intro y
    have h1 := tendsto_finset_sum (Finset.univ : Finset X) (fun x _ => hcoord x y)
    have h2 : Filter.Tendsto (fun k : ℕ => b y + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (b y)) := by
      have := (tendsto_const_nhds (x := b y)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    apply le_of_tendsto_of_tendsto' h1 h2
    intro k
    have hb := (hc (φ k)).2.2.2 y
    have hk : (k : ℝ) + 1 ≤ ((φ k + 1 : ℕ) : ℝ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1
    have : 1 / ((φ k + 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk
    exact hb.trans (by linarith)
  have hsum : ∑ y, ∑ x, c0 x y = ∑ y, b y := by
    rw [Finset.sum_comm, htot]
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcol_eq := (Finset.sum_eq_sum_iff_of_le (fun y _ => hcol y)).1 hsum
  exact ⟨c0, fun x y => (hc0 x y).1, hsupp, hrow, fun y => hcol_eq y (Finset.mem_univ _)⟩

end FH

theorem solution {X Y : Type} [Fintype X] [Fintype Y] (Γ : X → Y → Prop) (b : Y → ℝ)
    (b0 : ∀ y, 0 ≤ b y) (htot : ∑ y, b y = Fintype.card X)
    (hall : ∀ F : Finset X, (F.card : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), b y) :
    ∃ c : X → Y → ℝ, (∀ x y, 0 ≤ c x y) ∧ (∀ x y, ¬ Γ x y → c x y = 0) ∧
      (∀ x, ∑ y, c x y = 1) ∧ (∀ y, ∑ x, c x y = b y) :=
  FH.main Γ b b0 htot hall
