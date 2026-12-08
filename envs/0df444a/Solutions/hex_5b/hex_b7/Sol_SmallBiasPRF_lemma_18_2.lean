-- Prove2me | solution 2 for SmallBiasPRF.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:49:34.981634+00:00
-- url     : https://prove2.me/submissions/e84429bb-804e-46d0-8c03-b6209b088654

import Mathlib
import Definitions.hex_2f.hex_1b.Def_SmallBiasPRF_Lambda
import Definitions.hex_2e.hex_71.Def_SmallBiasPRF_statePoly

set_option autoImplicit false

namespace SB18
open SmallBiasPRF

lemma deg_lt_imp {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (P : MLPoly ι K)
    (h : P.deg < Fintype.card ι) : P Finset.univ = 0 := by
  classical
  by_contra hne
  have h1 : (Finset.univ : Finset ι).card ≤ P.deg := by
    unfold MLPoly.deg
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  rw [Finset.card_univ] at h1
  omega

lemma imp_deg_lt {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (P : MLPoly ι K)
    (hpos : 0 < Fintype.card ι) (h : P Finset.univ = 0) : P.deg < Fintype.card ι := by
  classical
  unfold MLPoly.deg
  rw [Finset.sup_lt_iff (show (⊥ : ℕ) < Fintype.card ι from hpos)]
  intro I hI
  have hne : I ≠ Finset.univ := by
    rintro rfl
    exact (Finset.mem_filter.mp hI).2 h
  exact (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq Finset.card_univ

lemma count_sum {α : Type*} (B : Finset α) (S : α → ZMod 3) :
    countVal B S 0 + countVal B S 1 + countVal B S 2 = B.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := S) (s := B)
    (t := (Finset.univ : Finset (ZMod 3))) (fun x _ => Finset.mem_univ _)
  rw [h]
  exact (Fin.sum_univ_three fun r : ZMod 3 => (B.filter fun a => S a = r).card).symm

lemma top_coeff {n : ℕ} (B : Finset (Fin n → ZMod 2)) {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B))) (ω : K)
    (S : (Fin n → ZMod 2) → ZMod 3) :
    statePoly X ω S Finset.univ =
      (countVal B S 0 : K) + (countVal B S 1 : K) * ω + (countVal B S 2 : K) * ω ^ 2 := by
  classical
  have h1 : statePoly X ω S Finset.univ = ∑ a ∈ B, ω ^ (S a).val := by
    unfold statePoly
    rw [Finset.sum_apply, ← Finset.sum_attach B (fun a => ω ^ (S a).val)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply]
    unfold delta
    rw [if_pos (Finset.subset_univ _), smul_eq_mul, mul_one]
  rw [h1, ← Finset.sum_fiberwise B S (fun a => ω ^ (S a).val)]
  have h2 : ∀ r : ZMod 3, ∑ a ∈ B with S a = r, ω ^ (S a).val = (countVal B S r : K) * ω ^ r.val := by
    intro r
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2] :
      ∀ a ∈ B.filter (fun a => S a = r), ω ^ (S a).val = ω ^ r.val)]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  simp only [h2]
  refine (Fin.sum_univ_three fun r : ZMod 3 => (countVal B S r : K) * ω ^ r.val).trans ?_
  show (countVal B S 0 : K) * ω ^ 0 + (countVal B S 1 : K) * ω ^ 1 + (countVal B S 2 : K) * ω ^ 2 = _
  rw [pow_zero, mul_one, pow_one]

lemma top_zero_iff {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (c0 c1 c2 : ℕ) :
    (c0 : K) + (c1 : K) * ω + (c2 : K) * ω ^ 2 = 0 ↔ (c0 % 2 = c1 % 2 ∧ c1 % 2 = c2 % 2) := by
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  have h110 : (1 : K) + ω ≠ 0 := by
    intro h
    have : ω ^ 2 = 0 := by linear_combination hω - h
    exact hω0 (pow_eq_zero_iff (by norm_num) |>.mp this)
  have h101 : (1 : K) + ω ^ 2 ≠ 0 := by
    intro h
    exact hω0 (by linear_combination hω - h)
  have h011 : ω + ω ^ 2 ≠ 0 := by
    intro h
    exact one_ne_zero (by linear_combination hω - h : (1 : K) = 0)
  rw [CharP.cast_eq_mod K 2 c0, CharP.cast_eq_mod K 2 c1, CharP.cast_eq_mod K 2 c2]
  rcases Nat.mod_two_eq_zero_or_one c0 with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one c1 with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one c2 with h2 | h2 <;>
  rw [h0, h1, h2] <;> simp <;>
  first
    | exact hω0
    | exact h011
    | exact h101
    | exact h110
    | exact pow_ne_zero 2 hω0
    | (linear_combination hω)

end SB18

open SmallBiasPRF in
theorem solution (n : ℕ) [NeZero n] (B : Finset (Fin n → ZMod 2)) (hB : B.Nonempty)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (S : (Fin n → ZMod 2) → ZMod 3) :
    ((statePoly X ω S).deg < Module.finrank (ZMod 2) (VB B) ↔ 1 ≤ gap X ω S) ∧
      (1 ≤ gap X ω S ↔ IsNoncontracting B S) := by
  classical
  have hD : Module.finrank (ZMod 2) (VB B) = Fintype.card ι := by
    rw [← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis X]
  have hfirst : (statePoly X ω S).deg < Module.finrank (ZMod 2) (VB B) ↔ 1 ≤ gap X ω S := by
    unfold gap
    omega
  refine ⟨hfirst, ?_⟩
  rw [← hfirst, hD]
  have htop : statePoly X ω S Finset.univ = 0 ↔ IsNoncontracting B S := by
    rw [SB18.top_coeff, SB18.top_zero_iff ω hω]
    rfl
  constructor
  · intro h
    exact htop.mp (SB18.deg_lt_imp _ h)
  · intro hnc
    refine SB18.imp_deg_lt _ ?_ (htop.mpr hnc)
    rw [← hD]
    -- a noncontracting state lives on at least two points, so `V_B ≠ 0`
    have hsum := SB18.count_sum B S
    have hcard : 0 < B.card := Finset.card_pos.mpr hB
    have h2 : 1 < B.card := by
      obtain ⟨e1, e2⟩ := hnc
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    have hex : ∃ c ∈ B, c ≠ 0 := by
      by_cases h0 : a = 0
      · exact ⟨b, hb, fun hb0 => hab (h0.trans hb0.symm)⟩
      · exact ⟨a, ha, h0⟩
    obtain ⟨c, hc, hc0⟩ := hex
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨c, Submodule.subset_span hc⟩, fun h => hc0 (congrArg Subtype.val h)⟩
