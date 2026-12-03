-- Prove2me | solution 1 for Sherbrooke.lowerHull_diff_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:48:16.773597+00:00
-- url     : https://prove2.me/submissions/c29bf561-265e-4fd4-8a86-357d658ecd48

import Definitions.hex_2a.hex_34.Def_Sherbrooke_lowerHull

open Filter Topology Set Sherbrooke

set_option autoImplicit false

lemma affine_slope_nonpos (Ξ : ℕ → ℝ) (hanti : Antitone Ξ)
    (a b : ℝ) (hbelow : ∀ k : ℕ, a * (k : ℝ) + b ≤ Ξ k) : a ≤ 0 := by
  by_contra ha
  have hap : 0 < a := lt_of_not_ge ha
  obtain ⟨k, hk⟩ := exists_nat_gt ((Ξ 0 - b) / a)
  have hk' : Ξ 0 - b < a * (k : ℝ) := by
    have h := (div_lt_iff₀ hap).mp hk
    nlinarith
  have h0 := hanti (Nat.zero_le k)
  have hb := hbelow k
  linarith

lemma hull_bdd_above (Ξ : ℕ → ℝ) (m : ℕ) :
    BddAbove {y : ℝ | ∃ a b : ℝ, (∀ k : ℕ, a * (k : ℝ) + b ≤ Ξ k) ∧
      y = a * (m : ℝ) + b} := by
  refine ⟨Ξ m, ?_⟩
  rintro y ⟨a, b, hb, rfl⟩
  exact hb m

lemma hull_has_lower (Ξ : ℕ → ℝ) (L : ℝ) (hL : ∀ k, L ≤ Ξ k) (m : ℕ) :
    L ∈ {y : ℝ | ∃ a b : ℝ, (∀ k : ℕ, a * (k : ℝ) + b ≤ Ξ k) ∧
      y = a * (m : ℝ) + b} := by
  refine ⟨0, L, ?_, ?_⟩ <;> simp_all

theorem solution (Ξ : ℕ → ℝ) (hanti : Antitone Ξ)
    (hbdd : BddBelow (Set.range Ξ)) :
    Antitone (lowerHull Ξ) ∧ BddBelow (Set.range (lowerHull Ξ)) ∧
      Filter.Tendsto (fun m : ℕ => lowerHull Ξ (m + 1) - lowerHull Ξ m) Filter.atTop
        (nhds 0) := by
  obtain ⟨L, hL⟩ := hbdd
  have hL' : ∀ k, L ≤ Ξ k := fun k => hL (Set.mem_range_self k)
  have hnonempty (m : ℕ) :
      {y : ℝ | ∃ a b : ℝ, (∀ k : ℕ, a * (k : ℝ) + b ≤ Ξ k) ∧
        y = a * (m : ℝ) + b}.Nonempty :=
    ⟨L, hull_has_lower Ξ L hL' m⟩
  have hantiHull : Antitone (lowerHull Ξ) := by
    intro m n hmn
    unfold lowerHull
    apply csSup_le (hnonempty n)
    rintro y ⟨a, b, hb, rfl⟩
    have ha : a ≤ 0 := affine_slope_nonpos Ξ hanti a b hb
    apply le_trans _ (le_csSup (hull_bdd_above Ξ m) ⟨a, b, hb, rfl⟩)
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    nlinarith
  have hbound : BddBelow (Set.range (lowerHull Ξ)) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact le_csSup (hull_bdd_above Ξ m) (hull_has_lower Ξ L hL' m)
  refine ⟨hantiHull, hbound, ?_⟩
  have hlim := tendsto_atTop_ciInf hantiHull hbound
  have hshift := hlim.comp (tendsto_add_atTop_nat 1)
  simpa using hshift.sub hlim
