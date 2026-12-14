-- Prove2me | solution 1 for UnitCapMCF.Excess.lemma5_band_is_cut
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:06.325503+00:00
-- url     : https://prove2.me/submissions/b610f9fb-a120-43c3-9828-8f083a8a7ebe

import Mathlib
import Definitions.hex_f2.hex_13.Def_UnitCapMCF_Excess_Setting

open UnitCapMCF.Excess

private lemma crossing_levels {x y : ℝ} {i : ℕ}
    (hx : ∃ a : ℤ, x = a) (hy : ∃ b : ℤ, y = b)
    (hstart : 3 * (i : ℝ) - 2 ≤ x) (hend : y < 3 * (i : ℝ) - 2)
    (hdrop : x - y ≤ 3) :
    (x = 3 * (i : ℝ) ∨ x = 3 * (i : ℝ) - 1 ∨ x = 3 * (i : ℝ) - 2) ∧
    (y = 3 * (i : ℝ) - 3 ∨ y = 3 * (i : ℝ) - 4 ∨ y = 3 * (i : ℝ) - 5) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← Int.cast_natCast (R := ℝ) i] at hstart hend ⊢
  generalize (i : ℤ) = m at hstart hend ⊢
  norm_cast at hstart hend hdrop ⊢
  omega

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (N : CostScaling.Refine.Network V) (ε : ℝ) (hε : 0 < ε)
    (f' f : V → V → ℝ) (p' p : V → ℝ)
    (hf' : CostScaling.Refine.IsEpsOptimal N (2 * ε) f' p')
    (hf : CostScaling.Refine.IsEpsOptimal N ε f p)
    (hd : ∀ v, ∃ k : ℤ, dlevel ε p' p v = k)
    (lam : ℕ)
    (hexc : ∀ v, 0 < CostScaling.Refine.excess N f v →
      (lam : ℝ) ≤ dlevel ε p' p v)
    (hdef : ∀ v, CostScaling.Refine.excess N f v < 0 →
      dlevel ε p' p v = 0)
    (i : ℕ) (hi : 1 ≤ i) (hile : 3 * i ≤ lam) :
    IsExcessDeficitCut N f' f (bandArcs N f' f ε p' p i) := by
  have drop (a b : V) (hab : (a, b) ∈ Eplus N f' f) :
      dlevel ε p' p a - dlevel ε p' p b ≤ 3 := by
    unfold Eplus at hab
    obtain ⟨he, hlt⟩ := Finset.mem_filter.mp hab
    change f a b < f' a b at hlt
    have hrev := (N.symm a b).mp he
    have hforward := hf.2 a b ⟨he, sub_pos.mpr (hlt.trans_le (hf'.1.1 a b he))⟩
    have hbacklt : f' b a < f b a := by
      rw [hf'.1.2 b a hrev, hf.1.2 b a hrev]
      exact neg_lt_neg hlt
    have hback := hf'.2 b a ⟨hrev, sub_pos.mpr (hbacklt.trans_le (hf.1.1 b a hrev))⟩
    unfold CostScaling.Refine.reducedCost at hforward hback
    unfold dlevel
    rw [← sub_div, div_le_iff₀ hε]
    linarith only [hforward, hback, N.cost_antisymm a b he]
  constructor
  · unfold bandArcs
    exact Finset.filter_subset _ _
  intro v w hv hw hpath
  suffices hhigh : 3 * (i : ℝ) - 2 ≤ dlevel ε p' p w by
    rw [hdef w hw] at hhigh
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith only [hi', hhigh]
  clear hw
  induction hpath with
  | refl =>
    have hle : 3 * (i : ℝ) ≤ lam := by exact_mod_cast hile
    linarith only [hle, hexc v hv]
  | @tail a b _ hab ih =>
    by_contra! hlo
    apply hab.2
    unfold bandArcs
    exact Finset.mem_filter.mpr
      ⟨hab.1, crossing_levels (hd a) (hd b) ih hlo (drop a b hab.1)⟩
