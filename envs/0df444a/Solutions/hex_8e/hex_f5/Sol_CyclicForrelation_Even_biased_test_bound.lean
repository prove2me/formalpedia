-- Prove2me | solution 1 for CyclicForrelation.Even.biased_test_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:24.494388+00:00
-- url     : https://prove2.me/submissions/783b85af-c4bd-4ffc-8599-277bf3745b21

import Theorems.hex_56.hex_b1.Thm_CyclicForrelation_Even_mask_flip_bijection
import Theorems.hex_84.hex_0d.Thm_CyclicForrelation_Even_biased_product_l1_bound
import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

open CyclicForrelation.Even

namespace CyclicForrelation.Even.Aux_btb

lemma sv_false : signValue false = 1 := by simp [signValue]

lemma sv_true : signValue true = -1 := by simp [signValue]

lemma w_nonneg (ε : ℝ) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ 1) (σ b : Bool) :
    0 ≤ (1 + 4 * ε * signValue σ * signValue b) / 2 := by
  cases σ <;> cases b <;> simp [signValue] <;> linarith

lemma w_sum (ε : ℝ) (σ : Bool) :
    ∑ b : Bool, (1 + 4 * ε * signValue σ * signValue b) / 2 = 1 := by
  cases σ <;> simp [signValue] <;> ring

lemma prod_w_sum {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ) (σ : Bool) :
    ∑ b : ι → Bool, ∏ i, (1 + 4 * ε * signValue σ * signValue (b i)) / 2 = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => (1 + 4 * ε * signValue σ * signValue b) / 2)]
  simp only [w_sum, Finset.prod_const_one]

lemma prod_nonneg' {ι : Type} [Fintype ι] (ε : ℝ) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ 1) (σ : Bool)
    (b : ι → Bool) : 0 ≤ ∏ i, (1 + 4 * ε * signValue σ * signValue (b i)) / 2 :=
  Finset.prod_nonneg (fun i _ => w_nonneg ε hε hε4 σ (b i))

/-- Marginalization of a product weight onto the coordinates in `P`. -/
lemma marg {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (w : Bool → ℝ) (hw : ∑ b, w b = 1) (H : ({y // P y} → Bool) → ℝ) :
    ∑ B : α → Bool, (∏ y, w (B y)) * H (fun i => B i.1) =
      ∑ b : {y // P y} → Bool, (∏ i, w (b i)) * H b := by
  rw [← (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  have hsplit : ∀ b2 : {y // ¬ P y} → Bool,
      (∏ y, w ((Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm (b1, b2) y)) =
        (∏ i, w (b1 i)) * ∏ i, w (b2 i) := by
    intro b2
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  have hres : ∀ b2 : {y // ¬ P y} → Bool,
      (fun i : {y // P y} => (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm (b1, b2) i.1)
        = b1 := by
    intro b2
    funext i
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  have hw2 : ∑ b2 : {y // ¬ P y} → Bool, ∏ i, w (b2 i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {y // ¬ P y}) (b : Bool) => w b)]
    simp only [hw, Finset.prod_const_one]
  calc ∑ b2 : {y // ¬ P y} → Bool,
        (∏ y, w ((Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm (b1, b2) y)) *
          H (fun i => (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm (b1, b2) i.1)
      = ∑ b2 : {y // ¬ P y} → Bool, ((∏ i, w (b1 i)) * H b1) * ∏ i, w (b2 i) := by
        refine Finset.sum_congr rfl (fun b2 _ => ?_)
        rw [hsplit b2, hres b2]
        ring
    _ = (∏ i, w (b1 i)) * H b1 := by rw [← Finset.mul_sum, hw2, mul_one]

lemma pick (p : Bool → ℝ) (x : Bool) :
    ∑ σ : Bool, p σ * (if x = σ then 1 else 0) ≤ (p false + p true + |p false - p true|) / 2 := by
  have h1 := le_abs_self (p false - p true)
  have h2 := neg_abs_le (p false - p true)
  cases x <;> simp [Fintype.sum_bool] <;> linarith

lemma general {α Aty : Type} [Fintype α] [DecidableEq α] [Fintype Aty] (P : α → Prop)
    [DecidablePred P] (ε : ℝ) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ 1) (F : Aty → (α → Bool) → Bool)
    (hF : ∀ B, ∃ Φ : Aty ≃ Aty, ∀ A, F (Φ A) B = F A (fun y => if P y then B y else false)) :
    ∑ A : Aty, ∑ B : α → Bool, ∑ σ : Bool,
      (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
        (if F A B = σ then 1 else 0) ≤
      (1 + 4 * ε * Real.sqrt ((((Finset.univ.filter P).card : ℕ) : ℝ))) *
        (Fintype.card Aty : ℝ) := by
  choose Φ hΦ using hF
  let ext : ({y // P y} → Bool) → α → Bool := fun b y => if h : P y then b ⟨y, h⟩ else false
  have hres : ∀ B : α → Bool, (fun y => if P y then B y else false) = ext (fun i => B i.1) := by
    intro B
    funext y
    by_cases h : P y <;> simp [ext, h]
  -- reindex the masks by Φ_B
  have step1 : ∀ B : α → Bool,
      ∑ A : Aty, ∑ σ : Bool, (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
        (if F A B = σ then 1 else 0) =
      ∑ A : Aty, ∑ σ : Bool, (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
        (if F A (ext (fun i => B i.1)) = σ then 1 else 0) := by
    intro B
    rw [← (Φ B).sum_comp]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [hΦ B A, hres B]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun B _ => step1 B)]
  rw [Finset.sum_comm]
  -- per mask bound
  set c : ℝ := (((Finset.univ.filter P).card : ℕ) : ℝ) with hc
  have hcard : (Fintype.card {y // P y} : ℝ) = c := by
    rw [hc, Fintype.card_subtype]
  have per : ∀ A : Aty,
      ∑ B : α → Bool, ∑ σ : Bool, (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
        (if F A (ext (fun i => B i.1)) = σ then 1 else 0) ≤ 1 + 4 * ε * Real.sqrt c := by
    intro A
    rw [Finset.sum_comm]
    have hm : ∀ σ : Bool,
        ∑ B : α → Bool, (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
          (if F A (ext (fun i => B i.1)) = σ then 1 else 0) =
        ∑ b : {y // P y} → Bool, (∏ i, (1 + 4 * ε * signValue σ * signValue (b i)) / 2) *
          (if F A (ext b) = σ then 1 else 0) :=
      fun σ => marg P (fun b => (1 + 4 * ε * signValue σ * signValue b) / 2) (w_sum ε σ)
        (fun b => if F A (ext b) = σ then 1 else 0)
    rw [Finset.sum_congr rfl (fun σ _ => hm σ), Finset.sum_comm]
    set p : Bool → ({y // P y} → Bool) → ℝ :=
      fun σ b => ∏ i, (1 + 4 * ε * signValue σ * signValue (b i)) / 2 with hp
    have h1 : ∑ b : {y // P y} → Bool, ∑ σ : Bool, p σ b * (if F A (ext b) = σ then 1 else 0)
        ≤ ∑ b : {y // P y} → Bool, (p false b + p true b + |p false b - p true b|) / 2 :=
      Finset.sum_le_sum (fun b _ => pick (fun σ => p σ b) (F A (ext b)))
    have hpf : ∀ b : {y // P y} → Bool,
        p false b = ∏ i, (1 + 4 * ε * signValue (b i)) / 2 := by
      intro b
      simp only [hp, sv_false, mul_one]
    have hpt : ∀ b : {y // P y} → Bool,
        p true b = ∏ i, (1 - 4 * ε * signValue (b i)) / 2 := by
      intro b
      simp only [hp, sv_true]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      ring
    have hl1 := biased_product_l1_bound (ι := {y // P y}) ε hε hε4
    rw [hcard] at hl1
    have hsf : ∑ b : {y // P y} → Bool, p false b = 1 := prod_w_sum ε false
    have hst : ∑ b : {y // P y} → Bool, p true b = 1 := prod_w_sum ε true
    have hab : ∑ b : {y // P y} → Bool, |p false b - p true b| ≤ 8 * ε * Real.sqrt c := by
      simpa only [hpf, hpt] using hl1
    have h2 : ∑ b : {y // P y} → Bool, (p false b + p true b + |p false b - p true b|) / 2 =
        ((∑ b : {y // P y} → Bool, p false b) + (∑ b : {y // P y} → Bool, p true b) +
          ∑ b : {y // P y} → Bool, |p false b - p true b|) / 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [h2, hsf, hst] at h1
    linarith
  calc _ ≤ ∑ _A : Aty, (1 + 4 * ε * Real.sqrt c) := Finset.sum_le_sum (fun A _ => per A)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end CyclicForrelation.Even.Aux_btb

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ 1)
    (L : List (Fin (2 * m) × Cube n)) (t : Fin (m - 1) → Cube n) (φ : List Bool → Bool) :
    ∑ A : Fin (m - 1) → Cube n → Bool, ∑ B : Cube n → Bool, ∑ σ : Bool,
      (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
        (if φ (L.map (fun p => plantedTuple t A B p.1 p.2)) = σ then 1 else 0) ≤
      (1 + 4 * ε * Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
        (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ))) *
        (Fintype.card (Fin (m - 1) → Cube n → Bool) : ℝ) := by
  have hF : ∀ B : Cube n → Bool, ∃ Φ : (Fin (m - 1) → Cube n → Bool) ≃ (Fin (m - 1) → Cube n → Bool),
      ∀ A, (fun A B => φ (L.map (fun p => plantedTuple t A B p.1 p.2))) (Φ A) B =
        (fun A B => φ (L.map (fun p => plantedTuple t A B p.1 p.2))) A (fun y => if ((⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L) then B y else false) := by
    intro B
    obtain ⟨Φ, hΦ⟩ := mask_flip_bijection n m hm L t B
    exact ⟨Φ, fun A => congrArg φ (hΦ A)⟩
  have key := CyclicForrelation.Even.Aux_btb.general (fun y : Cube n =>
        (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)
    ε hε hε4 (fun A B => φ (L.map (fun p => plantedTuple t A B p.1 p.2))) hF
  exact key
