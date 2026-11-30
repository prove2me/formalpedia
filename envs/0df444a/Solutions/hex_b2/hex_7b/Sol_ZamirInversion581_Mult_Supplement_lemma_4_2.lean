-- Prove2me | solution 1 for ZamirInversion581.Mult.Supplement.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:16:32.688209+00:00
-- url     : https://prove2.me/submissions/a8917aac-a639-4a05-9986-28e7ce24ce37

import Mathlib
import Definitions.hex_0a.hex_e9.Def_ZamirInversion581_Mult_Supplement_Statistics

set_option autoImplicit false

open ZamirInversion581.Mult.Supplement Pointwise

theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 < Fintype.card F) (ε : ℝ) (hε : 0 < ε) (P Phat : PMF F)
    (hp : 1 / (Fintype.card F - 1 : ℝ) + ε ≤ mass P 1)
    (hevent : distLaw Phat P ≤ ε ^ 2 / 10000) :
    let H := ambiguity ε Phat
    H ≠ ⊤ ∧
    (Nat.card H : ℝ) < 1 / (1 / (Fintype.card F - 1 : ℝ) + ε / 2) ∧
    Nat.card H ∣ Fintype.card F - 1 ∧
    (Nat.card H : ℝ) < (Fintype.card F - 1 : ℝ) ∧
    (Nat.card H : ℝ) < 2 / ε ∧
    (Nat.card H : ℝ) < 1 / (mass P 1 - ε / 4) := by
  classical
  intro H
  set ρ : ℝ := ε ^ 2 / 10000 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hshift : ∀ (a : Fˣ) (Q : PMF F) (z : F),
      mass (shift a Q) z = mass Q (((a⁻¹ : Fˣ) : F) * z) := by
    intro a Q z
    unfold mass shift
    rw [PMF.map_apply]
    rw [tsum_eq_single (((a⁻¹ : Fˣ) : F) * z)]
    · simp
    · intro x hx
      have : z ≠ (a : F) * x := by
        intro h; apply hx; rw [h]; simp
      simp [this]
  have hmass_le : ∀ (Q : PMF F) (z : F), mass Q z ≤ 1 := fun Q z => by
    unfold mass
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using Q.coe_le_one z)
  have hmass_nn : ∀ (Q : PMF F) (z : F), 0 ≤ mass Q z := fun Q z => ENNReal.toReal_nonneg
  have hsum_le : ∀ T : Finset Fˣ, ∑ g ∈ T, mass P (g : F) ≤ 1 := by
    intro T
    have h1 : ∑ g ∈ T, mass P (g : F) =
        ∑ z ∈ T.map ⟨((↑) : Fˣ → F), Units.val_injective⟩, mass P z := by
      rw [Finset.sum_map]; rfl
    have h2 : ∑ z : F, mass P z = 1 := by
      unfold mass
      rw [← ENNReal.toReal_sum (fun z _ => P.apply_ne_top z)]
      have h3 : ∑ z : F, P z = 1 := by rw [← P.tsum_coe, tsum_fintype]
      rw [h3]; simp
    rw [h1, ← h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hmass_nn P z)
  have hevent' : ∀ z, |mass Phat z - mass P z| ≤ ρ := by
    intro z
    exact (Finset.sup'_le_iff _ _).1 hevent z (Finset.mem_univ z)
  -- Good t g : the shift by g moves P by at most 8 t ρ
  let Good : ℕ → Fˣ → Prop := fun t g =>
    ∀ z : F, |mass P z - mass P (((g⁻¹ : Fˣ) : F) * z)| ≤ 8 * (t : ℝ) * ρ
  have hgen : ∀ a ∈ nearSymmetries ε Phat, Good 1 a := by
    intro a ha z
    have h6 := (Finset.sup'_le_iff _ _).1 ha.2 z (Finset.mem_univ z)
    rw [hshift] at h6
    have e1 := abs_le.1 (hevent' z)
    have e2 := abs_le.1 (hevent' (((a⁻¹ : Fˣ) : F) * z))
    have e3 := abs_le.1 h6
    rw [abs_le]
    simp only [Nat.cast_one]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have hinv : ∀ t g, Good t g → Good t g⁻¹ := by
    intro t g hg z
    have := hg ((g : F) * z)
    rw [abs_sub_comm]
    simpa using this
  have hmul : ∀ s t g h, Good s g → Good t h → Good (s + t) (g * h) := by
    intro s t g h hg hh z
    have h1 := hg z
    have h2 := hh (((g⁻¹ : Fˣ) : F) * z)
    have e : (((g * h)⁻¹ : Fˣ) : F) * z = ((h⁻¹ : Fˣ) : F) * (((g⁻¹ : Fˣ) : F) * z) := by
      rw [mul_inv_rev, Units.val_mul, mul_assoc]
    rw [e]
    calc |mass P z - mass P (((h⁻¹ : Fˣ) : F) * (((g⁻¹ : Fˣ) : F) * z))|
        ≤ |mass P z - mass P (((g⁻¹ : Fˣ) : F) * z)| +
          |mass P (((g⁻¹ : Fˣ) : F) * z) - mass P (((h⁻¹ : Fˣ) : F) * (((g⁻¹ : Fˣ) : F) * z))| :=
          abs_sub_le _ _ _
      _ ≤ 8 * (s : ℝ) * ρ + 8 * (t : ℝ) * ρ := add_le_add h1 h2
      _ = 8 * ((s + t : ℕ) : ℝ) * ρ := by push_cast; ring
  have hone : ∀ t, Good t 1 := by
    intro t z
    simp only [inv_one, Units.val_one, one_mul, sub_self, abs_zero]
    positivity
  -- the ball
  let S := nearSymmetries ε Phat
  let A : Finset Fˣ := Finset.univ.filter (fun g => g ∈ S ∨ g⁻¹ ∈ S ∨ g = 1)
  have h1A : (1 : Fˣ) ∈ A := by simp [A]
  have hAgood : ∀ g ∈ A, Good 1 g := by
    intro g hg
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rcases hg with hg | hg | hg
    · exact hgen g hg
    · simpa using hinv 1 _ (hgen _ hg)
    · rw [hg]; exact hone 1
  have hball : ∀ n : ℕ, ∀ g ∈ A ^ n, Good n g := by
    intro n
    induction n with
    | zero =>
      intro g hg
      rw [pow_zero, Finset.mem_one] at hg
      rw [hg]; exact hone 0
    | succ n ih =>
      intro g hg
      rw [pow_succ, Finset.mem_mul] at hg
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      exact hmul n 1 x y (ih x hx) (hAgood y hy)
  have hgrow : ∀ n : ℕ, n + 1 ≤ (A ^ n).card ∨ ∀ g ∈ H, g ∈ A ^ n := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rcases ih with ih | ih
      · by_cases heq : A ^ (n + 1) = A ^ n
        · right
          have key : ∀ x ∈ H, ∀ y ∈ A ^ n, y * x ∈ A ^ n := by
            intro x hx
            refine Subgroup.closure_induction'' (p := fun x _ => ∀ y ∈ A ^ n, y * x ∈ A ^ n)
              ?_ ?_ ?_ ?_ hx
            · intro x hxS y hy
              have hxA : x ∈ A := by simp [A, S, hxS]
              have := Finset.mul_mem_mul hy hxA
              rwa [← pow_succ, heq] at this
            · intro x hxS y hy
              have hxA : x⁻¹ ∈ A := by simp [A, S, hxS]
              have := Finset.mul_mem_mul hy hxA
              rwa [← pow_succ, heq] at this
            · intro y hy; simpa using hy
            · intro x₁ x₂ _ _ h₁ h₂ y hy
              rw [← mul_assoc]; exact h₂ _ (h₁ y hy)
          intro g hg
          rw [heq]
          simpa using key g hg 1 (Finset.one_mem_pow h1A)
        · left
          have hsub : A ^ n ⊆ A ^ (n + 1) := Finset.pow_subset_pow_right h1A (Nat.le_succ n)
          have hss : A ^ n ⊂ A ^ (n + 1) := Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm heq⟩
          have := Finset.card_lt_card hss
          omega
      · right
        intro g hg
        exact Finset.pow_subset_pow_right h1A (Nat.le_succ n) (ih g hg)
  -- numerics
  have hq' : (2 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hm1 : (1 : ℝ) < (Fintype.card F - 1 : ℝ) := by linarith
  have hm0 : (0 : ℝ) < (Fintype.card F - 1 : ℝ) := by linarith
  have hinvm : 0 < 1 / (Fintype.card F - 1 : ℝ) := by positivity
  set p := mass P 1 with hpdef
  have hp1 : p ≤ 1 := hmass_le P 1
  have hε1 : ε < 1 := by linarith
  set c := p - ε / 4 with hcdef
  have hc : 1 / (Fintype.card F - 1 : ℝ) + 3 * ε / 4 ≤ c := by linarith
  have hcpos : 0 < c := by linarith
  set L : ℕ := ⌈2 / ε⌉₊ with hLdef
  have hL1 : 2 / ε ≤ (L : ℝ) := Nat.le_ceil _
  have hL2 : (L : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hLe : 2 ≤ (L : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right hL1 hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at this
  have hLe2 : (L : ℝ) * ε < 2 + ε := by
    have := mul_lt_mul_of_pos_right hL2 hε
    rwa [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at this
  have h8L : 8 * (L : ℝ) * ρ < ε / 4 := by
    rw [hρ]
    nlinarith [mul_lt_mul_of_pos_right hLe2 hε]
  have hheavy : ∀ g ∈ A ^ L, c < mass P (g : F) := by
    intro g hg
    have h := hball L g hg (g : F)
    rw [Units.inv_mul] at h
    have := (abs_le.1 h).1
    rw [hcdef, hpdef]
    linarith
  have hHsub : ∀ g ∈ H, g ∈ A ^ L := by
    rcases hgrow L with hcard | hsub
    · exfalso
      have hlow : ((A ^ L).card : ℝ) * c ≤ ∑ g ∈ A ^ L, mass P (g : F) := by
        have := Finset.card_nsmul_le_sum (A ^ L) (fun g => mass P (g : F)) c
          (fun g hg => (hheavy g hg).le)
        simpa [nsmul_eq_mul] using this
      have hcard' : (L : ℝ) + 1 ≤ ((A ^ L).card : ℝ) := by exact_mod_cast hcard
      have hsum := hsum_le (A ^ L)
      have h3 : ((L : ℝ) + 1) * c ≤ ((A ^ L).card : ℝ) * c :=
        mul_le_mul_of_nonneg_right hcard' hcpos.le
      nlinarith
    · exact hsub
  -- the bound |H| * c < 1
  let TH : Finset Fˣ := Finset.univ.filter (fun g => g ∈ H)
  have hTHcard : Nat.card H = TH.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (by intro x; simp [TH]))
  have hTHne : TH.Nonempty := ⟨1, by simp [TH, H.one_mem]⟩
  have hHc : (Nat.card H : ℝ) * c < 1 := by
    have hlt := Finset.sum_lt_sum_of_nonempty hTHne (f := fun _ => c)
      (g := fun g : Fˣ => mass P (g : F))
      (fun g hg => hheavy g (hHsub g (by simpa [TH] using hg)))
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    rw [hTHcard]
    linarith [hsum_le TH]
  have hHlt : (Nat.card H : ℝ) < 1 / c := by
    rw [lt_div_iff₀ hcpos]; exact hHc
  have hA1 : (Nat.card H : ℝ) < 1 / (1 / (Fintype.card F - 1 : ℝ) + ε / 2) := by
    refine hHlt.trans (one_div_lt_one_div_of_lt (by positivity) ?_)
    linarith
  have hA2 : (Nat.card H : ℝ) < (Fintype.card F - 1 : ℝ) := by
    refine hA1.trans ?_
    have := one_div_lt_one_div_of_lt hinvm
      (lt_add_of_pos_right (1 / (Fintype.card F - 1 : ℝ)) (by positivity : (0:ℝ) < ε / 2))
    rwa [one_div_one_div] at this
  have hA3 : (Nat.card H : ℝ) < 2 / ε := by
    refine hA1.trans ?_
    have := one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < ε / 2)
      (lt_add_of_pos_left (ε / 2) hinvm)
    rwa [one_div_div] at this
  have hdvd : Nat.card H ∣ Fintype.card F - 1 := by
    have := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at this
  refine ⟨?_, hA1, hdvd, hA2, hA3, hHlt⟩
  intro hH
  have hc1 : Nat.card H = Fintype.card F - 1 := by
    rw [hH, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hc1, Nat.cast_sub (by omega)] at hA2
  simp at hA2
