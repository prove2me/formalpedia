-- Prove2me | solution 1 for SpectralAmpFQ.eq_26_sos_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:33:16.456851+00:00
-- url     : https://prove2.me/submissions/80cc9ca2-4c3f-42e6-a091-6b5ef6a36901

import Mathlib
import Definitions.hex_06.hex_8a.Def_SpectralAmpFQ_SOS

set_option autoImplicit false

open Finset Matrix SpectralAmpFQ
open Classical
open scoped Matrix ComplexOrder

noncomputable section

private theorem mem_box {r : ℤ} {v : Mom} : v ∈ box r ↔ ∀ i, -r ≤ v i ∧ v i ≤ r := by
  simp [SpectralAmpFQ.box, Fintype.mem_piFinset]

private theorem neg_mem {n : ℕ} {ν : Mom} (h : ν ∈ gridG0 n) : -ν ∈ gridG0 n := by
  simp only [gridG0, mem_erase, mem_box] at h ⊢
  exact ⟨neg_ne_zero.mpr h.1, fun i => by
    have hi := h.2 i
    change -((n : ℤ) - 1) ≤ -ν i ∧ -ν i ≤ (n : ℤ) - 1
    omega⟩

private theorem sub_mem_big {n : ℕ} (hn : Odd n) {p ν : Mom}
    (hp : p ∈ gridG n) (hν : ν ∈ gridG0 n) : p - ν ∈ gridB n := by
  obtain ⟨a, ha⟩ := hn
  simp only [gridG, gridG0, gridB, mem_erase, mem_box] at hp hν ⊢
  intro i
  have h := hp i
  have h' := hν.2 i
  change - (3 * (((n : ℤ) - 1) / 2)) ≤ p i - ν i ∧
    p i - ν i ≤ 3 * (((n : ℤ) - 1) / 2)
  omega

private theorem ksq_factor (Ω : ℝ) (ν : Mom) :
    kSq Ω ν = (2 * Real.pi / cbrtVol Ω)^2 * sqNorm ν := by
  rw [kSq, sqNorm, mul_sum]
  apply sum_congr rfl
  intro w _
  unfold kvec
  ring

private theorem sqnorm_pos {ν : Mom} (h : ν ≠ 0) : 0 < sqNorm ν := by
  unfold sqNorm
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ν i ≠ 0 := by
    by_contra! hh
    exact h (funext hh)
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ _, by exact sq_pos_of_ne_zero (by exact_mod_cast hi)⟩

private theorem cnu_formula {Ω : ℝ} (hΩ : 0 < Ω) {ν : Mom} (hν : ν ≠ 0) :
    Cnu Ω ν = 1 / (2 * Real.pi * cbrtVol Ω * sqNorm ν) := by
  have hc : 0 < cbrtVol Ω := Real.rpow_pos_of_pos hΩ _
  have hc3 : cbrtVol Ω ^ 3 = Ω := by
    rw [cbrtVol, ← Real.rpow_mul_natCast hΩ.le]
    norm_num
  have hq := sqnorm_pos hν
  rw [Cnu, ksq_factor]
  field_simp [hc.ne', hΩ.ne', hq.ne', Real.pi_ne_zero]
  rw [hc3]

private theorem cnu_pos {Ω : ℝ} (hΩ : 0 < Ω) {ν : Mom} (hν : ν ≠ 0) : 0 < Cnu Ω ν := by
  rw [cnu_formula hΩ hν]
  exact one_div_pos.mpr (by positivity [Real.pi_pos, Real.rpow_pos_of_pos hΩ (1 / 3), sqnorm_pos hν])

private theorem ksq_neg (Ω : ℝ) (ν : Mom) : kSq Ω (-ν) = kSq Ω ν := by
  simp [kSq, kvec, neg_div]

private theorem kdot_neg (Ω : ℝ) (ν : Mom) (R : Fin 3 → ℝ) :
    kdot Ω (-ν) R = -kdot Ω ν R := by
  simp [kdot, kvec, neg_div, ← sum_neg_distrib]

private abbrev sh (η n : ℕ) (j : Fin η) (ν : Mom) : Matrix (Reg η n) (Reg η n) ℂ :=
  liftAt j (shiftOp ν)

private theorem star_sh (η n : ℕ) (j : Fin η) (ν : Mom) :
    (sh η n j ν)ᴴ = sh η n j (-ν) := by
  classical
  ext x y
  have ho : (∀ i, i ≠ j → y i = x i) ↔ (∀ i, i ≠ j → x i = y i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  have hj : (y j : Mom) = x j - ν ↔ (x j : Mom) = y j - -ν := by
    rw [sub_neg_eq_add, eq_sub_iff_add_eq, eq_comm (a := (x j : Mom))]
  simp only [conjTranspose_apply, liftAt, shiftOp, apply_ite, star_one, star_zero,
    Subtype.coe_inj, ho, hj]
  split_ifs <;> rfl

private def matrixGram {α β : Type*} [Fintype β] (A : Matrix β α ℂ) : Matrix α α ℂ := Aᴴ * A

private theorem gram_entry {α β : Type*} [Fintype β] (f : α → β → Prop)
    [DecidableRel f] (hinj : ∀ a x y, f x a → f y a → x = y)
    (hfun : ∀ x a b, f x a → f x b → a = b) (x y : α) :
    matrixGram (Matrix.of fun (a : β) (b : α) => if f b a then 1 else 0) x y =
      if x = y ∧ ∃ a, f x a then 1 else 0 := by
  classical
  simp only [matrixGram, mul_apply, conjTranspose_apply, of_apply]
  by_cases h : x = y
  · subst y
    by_cases he : ∃ a, f x a
    · rw [if_pos ⟨rfl, he⟩]
      obtain ⟨a, ha⟩ := he
      rw [sum_eq_single a]
      · simp [ha]
      · intro b _ hb
        simp [show ¬ f x b from fun h => hb (hfun x b a h ha)]
      · simp
    · simp [show ∀ a, ¬ f x a from fun a hh => he ⟨a, hh⟩]
  · rw [if_neg (fun hh => h hh.1)]
    apply sum_eq_zero
    intro a _
    by_cases hx : f x a
    · simp [hx, show ¬ f y a from fun hy => h (hinj a x y hx hy)]
    · simp [hx]

private def shifted {η : ℕ} {S T : Finset Mom} (j : Fin η) (ν : Mom)
    (x : Fin η → S) (y : Fin η → T) : Prop :=
  ∀ i, (y i : Mom) = (x i : Mom) - if i = j then ν else 0

private theorem matches_iff {η : ℕ} {S T : Finset Mom} (j : Fin η) (ν : Mom)
    (x : Fin η → S) (y : Fin η → T) :
    shifted j ν x y ↔ (∀ i, i ≠ j → (y i : Mom) = x i) ∧ (y j : Mom) = x j - ν := by
  unfold shifted
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i, by simpa using h j⟩
  · rintro ⟨h,hj⟩ i
    by_cases hi : i = j
    · subst i
      simpa using hj
    · simpa [hi] using h i hi

private theorem gram_lift {η : ℕ} {S T : Finset Mom} (j : Fin η) (ν : Mom) (P : (Fin η → S) → Prop)
    [DecidablePred P] (A : Matrix T S ℂ)
    (hA : ∀ a b, A a b = if (a : Mom) = b - ν then 1 else 0)
    (x y : Fin η → S) :
    matrixGram (β := Fin η → ↥T) (fun a b => if P b then liftAt j A a b else 0) x y =
      if x = y ∧ (P x ∧ ∃ a : Fin η → T, shifted j ν x a) then 1 else 0 := by
  classical
  let f (b : Fin η → S) (a : Fin η → T) := P b ∧ shifted j ν b a
  have he : ((fun a b => if P b then liftAt j A a b else 0) : Matrix (Fin η → T) (Fin η → S) ℂ) =
      (Matrix.of fun (a : Fin η → T) (b : Fin η → S) => if f b a then 1 else 0) := by
    ext a b
    simp [f, liftAt, matches_iff, hA, ite_and]
  rw [he, gram_entry f]
  · by_cases h : P x <;> simp [f, h]
  · intro a b c hb hc
    funext i
    apply Subtype.ext
    exact sub_left_injective ((hb.2 i).symm.trans (hc.2 i))
  · intro b a c ha hc
    funext i
    exact Subtype.ext ((ha.2 i).trans (hc.2 i).symm)

private theorem exists_match {η n : ℕ} (j : Fin η) (ν : Mom) (x : Reg η n) :
    (∃ a : Reg η n, shifted j ν x a) ↔ (x j : Mom) - ν ∈ gridG n := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← ((matches_iff j ν x a).mp ha).2]
    exact (a j).property
  · intro hx
    refine ⟨Function.update x j ⟨_,hx⟩, (matches_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · intro i hi
      simp [Function.update_of_ne hi]
    · simp [Function.update_self]

private theorem gram_sh_add_x (η n : ℕ) (hn : Odd n) (j : Fin η) {ν : Mom}
    (hν : ν ∈ gridG0 n) :
    (sh η n j ν)ᴴ * sh η n j ν + (Xtilde η n j ν)ᴴ * Xtilde η n j ν = 1 := by
  classical
  ext x y
  have hs := gram_lift (T := gridG n) j ν (fun _ : Reg η n => True) (shiftOp ν) (fun _ _ => rfl) x y
  simp only [if_true, true_and, exists_match] at hs
  let A : Matrix (gridB n) (gridG n) ℂ := shiftOp ν
  have hX : Xtilde η n j ν =
      (fun a b => if (b j : Mom) - ν ∉ gridG n then liftAt j A a b else 0) := by
    ext a b
    simp [Xtilde, Xsingle, liftAt, A, shiftOp]
    split_ifs <;> simp_all
  have he : ∃ a : Fin η → ↥(gridB n), shifted j ν x a := by
    refine ⟨fun i => ⟨(x i : Mom) - if i = j then ν else 0, ?_⟩, fun _ => rfl⟩
    by_cases hi : i = j
    · simpa [hi] using sub_mem_big hn (x i).property hν
    · have hc := (mem_box.mp (x i).property)
      simp only [if_neg hi, sub_zero, gridB, mem_box]
      intro k
      have hk := hc k
      obtain ⟨a,ha⟩ := hn
      omega
  change matrixGram (sh η n j ν) x y + matrixGram (Xtilde η n j ν) x y = _
  rw [hX, hs, gram_lift j ν _ A (fun _ _ => rfl), one_apply]
  by_cases hxy : x = y
  · subst y
    by_cases hg : (x j : Mom) - ν ∈ gridG n <;> simp [hg, he]
  · simp [hxy]

private theorem kinetic (η n : ℕ) (Ω : ℝ) :
    ∑ j : Fin η, ∑ w : Fin 3, (Tjw η n Ω j w)ᴴ * Tjw η n Ω j w = kinT η n Ω := by
  classical
  have lift_diag (j : Fin η) (f : ↥(gridG n) → ℂ) :
      liftAt j (diagonal f) = diagonal (fun x : Reg η n => f (x j)) := by
    ext x y
    have he : (∀ i, i ≠ j → x i = y i) ∧ x j = y j ↔ x = y := by
      constructor
      · rintro ⟨h,hj⟩
        funext i
        by_cases hi : i = j
        · simpa [hi] using hj
        · exact h i hi
      · rintro rfl
        simp
    simp [liftAt, diagonal_apply, ← ite_and, he]
  unfold kinT
  apply sum_congr rfl
  intro j _
  simp only [Tjw, lift_diag, ← diagonal_smul, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst y
    simp only [Matrix.sum_apply, diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
    unfold kSq
    rw [sum_div, Complex.ofReal_sum]
    apply sum_congr rfl
    intro w _
    change star ((_ : ℂ) * ((_ : ℤ) : ℂ)) * _ = _
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have habs : ((|(x j : Mom) w| : ℤ) : ℝ) ^ 2 = ((x j : Mom) w : ℝ) ^ 2 := by
      rw [Int.cast_abs, sq_abs]
    unfold kvec
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    calc
      _ = (Real.sqrt 2) ^ 2 * Real.pi ^ 2 / cbrtVol Ω ^ 2 *
          ((|(x j : Mom) w| : ℤ) : ℝ) ^ 2 := by ring
      _ = _ := by rw [hs, habs]; ring
  · simp [Matrix.sum_apply, hxy]

private abbrev rhoPlus (Ω : ℝ) {L : ℕ} (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ)
    (ν : Mom) : ℂ :=
  ∑ ℓ, (ζ ℓ : ℂ) * Complex.exp (Complex.I * (kdot Ω ν (R ℓ) : ℂ))

private theorem rho_neg (Ω : ℝ) {L : ℕ} (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ)
    (ν : Mom) : rhoMinus Ω ζ R (-ν) = rhoPlus Ω ζ R ν := by
  simp [rhoMinus, kdot_neg]

private theorem rho_star (Ω : ℝ) {L : ℕ} (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ)
    (ν : Mom) : star (rhoMinus Ω ζ R ν) = rhoPlus Ω ζ R ν := by
  simp [rhoMinus, ← Complex.exp_conj]

private theorem sum_neg_grid {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Mom → M) :
    ∑ ν ∈ gridG0 n, f (-ν) = ∑ ν ∈ gridG0 n, f ν := by
  refine sum_bij (fun ν _ => -ν) (fun _ h => neg_mem h) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    exact neg_injective h
  · intro a ha
    exact ⟨-a, neg_mem ha, neg_neg a⟩

private theorem rho_gram (η n L : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ)
    (ν : Mom) :
    (Vtilde η n Ω ζ R ν)ᴴ * Vtilde η n Ω ζ R ν =
      (Vtilde0 η n ν)ᴴ * Vtilde0 η n ν
      - rhoMinus Ω ζ R ν • (Vtilde0 η n ν)ᴴ
      - rhoPlus Ω ζ R ν • Vtilde0 η n ν
      + ((‖rhoPlus Ω ζ R ν‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) := by
  have hprod : rhoMinus Ω ζ R ν * rhoPlus Ω ζ R ν = ((‖rhoPlus Ω ζ R ν‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg star (rho_star Ω ζ R ν)
    rw [star_star] at h
    rw [h, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  simp only [Vtilde, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    rho_star, sub_mul, mul_sub, Matrix.mul_smul, smul_mul, one_mul, mul_one,
    smul_smul, hprod]
  abel

private theorem gram_split (η n : ℕ) (hn : Odd n) {ν : Mom} (hν : ν ∈ gridG0 n) :
    (Vtilde0 η n ν)ᴴ * Vtilde0 η n ν +
      (∑ j : Fin η, (Xtilde η n j ν)ᴴ * Xtilde η n j ν) =
      (∑ i : Fin η, ∑ j ∈ univ.filter (fun j : Fin η => j ≠ i),
          sh η n i (-ν) * sh η n j ν) + (η : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) := by
  unfold Vtilde0
  simp only [conjTranspose_sum]
  rw [sum_mul]
  simp_rw [mul_sum]
  have hs (i : Fin η) :
      (∑ j : Fin η, (sh η n i ν)ᴴ * sh η n j ν) =
        (∑ j ∈ univ.filter (fun j : Fin η => j ≠ i), sh η n i (-ν) * sh η n j ν) +
        (sh η n i ν)ᴴ * sh η n i ν := by
    rw [← sum_erase_add univ (fun j => (sh η n i ν)ᴴ * sh η n j ν) (mem_univ i),
      filter_ne', star_sh]
  simp_rw [hs]
  rw [sum_add_distrib, add_assoc, ← sum_add_distrib]
  simp only [gram_sh_add_x η n hn _ hν, sum_const, card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

private theorem inter_weighted (η n : ℕ) (Ω : ℝ) :
    interV η n Ω = ∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) •
      (∑ i : Fin η, ∑ j ∈ univ.filter (fun j : Fin η => j ≠ i),
          sh η n i (-ν) * sh η n j ν) := by
  unfold interV
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ν _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  rw [← Complex.ofReal_mul]
  unfold Cnu
  ring

private theorem nuc_weighted (η n L : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) :
    nucU η n Ω ζ R =
      -(∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • (rhoPlus Ω ζ R ν • Vtilde0 η n ν)) -
       (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • (rhoMinus Ω ζ R ν • (Vtilde0 η n ν)ᴴ)) := by
  have he : (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • (rhoMinus Ω ζ R ν • (Vtilde0 η n ν)ᴴ)) =
      ∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • (rhoPlus Ω ζ R ν • Vtilde0 η n ν) := by
    rw [← sum_neg_grid]
    apply sum_congr rfl
    intro ν _
    have hv : (Vtilde0 η n (-ν))ᴴ = Vtilde0 η n ν := by
      unfold Vtilde0
      rw [conjTranspose_sum]
      exact sum_congr rfl fun j _ => by rw [star_sh, neg_neg]
    rw [hv, rho_neg]
    simp [Cnu, ksq_neg]
  rw [he]
  unfold nucU
  rw [sub_eq_add_neg, ← neg_add, ← two_smul ℕ]
  congr 1
  simp only [Vtilde0, smul_sum, sum_smul, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [sum_comm (s := (univ : Finset (Fin η))) (t := gridG0 n)]
  rw [sum_comm (s := (univ : Finset (Fin L))) (t := gridG0 n)]
  apply sum_congr rfl
  intro ν _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro ℓ _
  congr 1
  simp only [Cnu, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change _ = (2 : ℂ) * _
  ring

theorem solution (η n : ℕ) (hn : Odd n) (Ω : ℝ) (hΩ : 0 < Ω) (L : ℕ)
    (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) :
    Ham η n Ω ζ R + ((shiftBeta η n Ω ζ R : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) =
        (∑ j : Fin η, ∑ w : Fin 3, (Tjw η n Ω j w)ᴴ * Tjw η n Ω j w)
        + (∑ ν ∈ gridG0 n, ((Cnu Ω ν : ℝ) : ℂ) • ((Vtilde η n Ω ζ R ν)ᴴ * Vtilde η n Ω ζ R ν))
        + (∑ j : Fin η, ∑ ν ∈ gridG0 n,
            ((Cnu Ω ν : ℝ) : ℂ) • ((Xtilde η n j ν)ᴴ * Xtilde η n j ν)) ∧
    shiftBeta η n Ω ζ R =
      (η : ℝ) * (∑ ν ∈ gridG0 n, 1 / (2 * Real.pi * cbrtVol Ω * sqNorm ν))
        + ∑ ν ∈ gridG0 n, 1 / (2 * Real.pi * cbrtVol Ω * sqNorm ν) *
            ‖∑ ℓ, (ζ ℓ : ℂ) * Complex.exp (Complex.I * (kdot Ω ν (R ℓ) : ℂ))‖ ^ 2 ∧
    0 ≤ shiftBeta η n Ω ζ R ∧
    (1 ≤ η → 3 ≤ n → 0 < shiftBeta η n Ω ζ R) ∧
    (Ham η n Ω ζ R + ((shiftBeta η n Ω ζ R : ℝ) : ℂ) •
      (1 : Matrix (Reg η n) (Reg η n) ℂ)).PosSemidef := by
  have hc (ν : Mom) (hν : ν ∈ gridG0 n) : 0 < Cnu Ω ν :=
    cnu_pos hΩ (mem_erase.mp hν).1
  have hb : 0 ≤ betaNuc n Ω ζ R :=
    sum_nonneg fun ν hν => mul_nonneg (hc ν hν).le (sq_nonneg _)
  have he :
      Ham η n Ω ζ R + (shiftBeta η n Ω ζ R : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) =
        (∑ j : Fin η, ∑ w : Fin 3, (Tjw η n Ω j w)ᴴ * Tjw η n Ω j w) +
        (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • ((Vtilde η n Ω ζ R ν)ᴴ * Vtilde η n Ω ζ R ν)) +
        (∑ j : Fin η, ∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) •
          ((Xtilde η n j ν)ᴴ * Xtilde η n j ν)) := by
    have hshift : (shiftBeta η n Ω ζ R : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) =
        (∑ ν ∈ gridG0 n, (η : ℂ) • ((Cnu Ω ν : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ))) +
        (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) •
          (((‖rhoPlus Ω ζ R ν‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ))) := by
      simp only [shiftBeta, lamOut, betaNuc, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_sum, add_smul, mul_sum, sum_smul, smul_smul]
    have hx : (∑ j : Fin η, ∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) •
        ((Xtilde η n j ν)ᴴ * Xtilde η n j ν)) =
        ∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • ∑ j : Fin η, (Xtilde η n j ν)ᴴ * Xtilde η n j ν := by
      rw [sum_comm]
      simp only [smul_sum]
    rw [kinetic, Ham, inter_weighted, nuc_weighted, hshift, hx]
    simp only [rho_gram, smul_sub, smul_add, sum_sub_distrib, sum_add_distrib]
    have hg : (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • ((Vtilde0 η n ν)ᴴ * Vtilde0 η n ν)) +
        (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • ∑ j : Fin η, (Xtilde η n j ν)ᴴ * Xtilde η n j ν) =
        (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • ∑ i : Fin η,
          ∑ j ∈ univ.filter (fun j : Fin η => j ≠ i), sh η n i (-ν) * sh η n j ν) +
        (∑ ν ∈ gridG0 n, (η : ℂ) • ((Cnu Ω ν : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ))) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro ν hν
      rw [← smul_add, gram_split η n hn hν, smul_add, smul_comm (Cnu Ω ν : ℂ)]
    calc
      _ = kinT η n Ω +
          ((∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • ∑ i : Fin η,
              ∑ j ∈ univ.filter (fun j : Fin η => j ≠ i), sh η n i (-ν) * sh η n j ν) +
           (∑ ν ∈ gridG0 n, (η : ℂ) • ((Cnu Ω ν : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ)))) +
          (-(∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • (rhoPlus Ω ζ R ν • Vtilde0 η n ν)) -
           (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) • (rhoMinus Ω ζ R ν • (Vtilde0 η n ν)ᴴ)) +
           (∑ ν ∈ gridG0 n, (Cnu Ω ν : ℂ) •
             (((‖rhoPlus Ω ζ R ν‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ)))) := by abel
      _ = _ := by rw [← hg]; abel
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · have hf : ∀ ν ∈ gridG0 n, Cnu Ω ν = 1 / (2 * Real.pi * cbrtVol Ω * sqNorm ν) :=
      fun ν hν => cnu_formula hΩ (mem_erase.mp hν).1
    simp only [shiftBeta, lamOut, betaNuc]
    congr 1
    · rw [sum_congr rfl hf]
    · exact sum_congr rfl fun ν hν => by rw [hf ν hν]
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun ν hν => (hc ν hν).le)) hb
  · intro hη hn'
    have hv : (fun _ : Fin 3 => (1 : ℤ)) ∈ gridG0 n := by
      simp only [gridG0, mem_erase, mem_box]
      refine ⟨fun hh => by have := congrFun hh (0 : Fin 3); norm_num at this, fun _ => ?_⟩
      omega
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast (show 0 < η by omega))
        (sum_pos' (fun ν hν => (hc ν hν).le) ⟨_, hv, hc _ hv⟩)) hb
  · rw [he]
    refine ((posSemidef_sum _ fun j _ => posSemidef_sum _ fun w _ =>
      posSemidef_conjTranspose_mul_self _).add
        (posSemidef_sum _ fun ν hν => ?_)).add
          (posSemidef_sum _ fun j _ => posSemidef_sum _ fun ν hν => ?_)
    all_goals
      exact (posSemidef_conjTranspose_mul_self _).smul
        (by exact_mod_cast (hc _ hν).le : (0 : ℂ) ≤ (Cnu Ω _ : ℂ))
