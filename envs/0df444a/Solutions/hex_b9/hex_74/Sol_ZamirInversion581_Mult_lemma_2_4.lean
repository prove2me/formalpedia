-- Prove2me | solution 1 for ZamirInversion581.Mult.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:40:54.265882+00:00
-- url     : https://prove2.me/submissions/e17818c2-6ad0-4a3d-aa53-ec70144f846f

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_f1.hex_22.Def_ZamirInversion581_Mult_RankOneWalk

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZamirInversion581.Mult.F24

open Matrix ComplexConjugate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem exists_psi : ∃ ψ : AddChar F ℂ, ψ 1 ≠ 1 :=
  AddChar.exists_apply_ne_zero.2 one_ne_zero

theorem sum_psi_lin {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (φ : V →ₗ[F] F) (hφ : φ ≠ 0) :
    ∑ v, ψ (φ v) = 0 := by
  obtain ⟨v0, hv0⟩ : ∃ v, φ v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hφ (LinearMap.ext h)
  have hne : ψ.compAddMonoidHom φ.toAddMonoidHom ≠ 1 := by
    rw [AddChar.ne_one_iff]
    refine ⟨(φ v0)⁻¹ • v0, ?_⟩
    simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hv0, hψ]
  simpa using AddChar.sum_eq_zero_of_ne_one hne

def dotLin {ι : Type*} [Fintype ι] (w : ι → F) : (ι → F) →ₗ[F] F where
  toFun v := ∑ j, w j * v j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

theorem sum_psi_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (w : ι → F) :
    ∑ v : ι → F, ψ (∑ j, w j * v j) =
      if w = 0 then (Fintype.card (ι → F) : ℂ) else 0 := by
  split_ifs with hw
  · subst hw; simp
  · have hφ : dotLin w ≠ 0 := by
      intro h
      apply hw
      funext j
      have := LinearMap.congr_fun h (Pi.single j 1)
      simpa [dotLin, Pi.single_apply] using this
    exact sum_psi_lin ψ hψ (dotLin w) hφ

def pair {n : ℕ} (H X : Matrix (Fin n) (Fin n) F) : F := ∑ i, ∑ j, H i j * X i j

def pairLin {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F →ₗ[F] F where
  toFun X := pair H X
  map_add' x y := by simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [pair, Finset.mul_sum, mul_left_comm]

theorem pair_comm {n : ℕ} (H X : Matrix (Fin n) (Fin n) F) : pair H X = pair X H := by
  simp [pair, mul_comm]

theorem pair_sub {n : ℕ} (H X Y : Matrix (Fin n) (Fin n) F) :
    pair H (X - Y) = pair H X - pair H Y := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_zero_left {n : ℕ} (X : Matrix (Fin n) (Fin n) F) : pair 0 X = 0 := by
  simp [pair]

theorem sum_psi_pair {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (Z : Matrix (Fin n) (Fin n) F) :
    ∑ H, ψ (pair H Z) =
      if Z = 0 then (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) else 0 := by
  split_ifs with hZ
  · subst hZ; simp [pair]
  · have hφ : pairLin Z ≠ 0 := by
      intro h
      apply hZ
      ext i j
      have := LinearMap.congr_fun h (Matrix.single i j 1)
      change pair Z (Matrix.single i j 1) = 0 at this
      rw [Matrix.zero_apply, ← this]
      unfold pair
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Matrix.single_apply, Ne.symm hb]) (by simp),
        Finset.sum_eq_single j (fun b _ hb => by simp [Matrix.single_apply, Ne.symm hb]) (by simp)]
      simp
    have := sum_psi_lin ψ hψ (pairLin Z) hφ
    change ∑ v, ψ (pair Z v) = 0 at this
    calc ∑ H, ψ (pair H Z) = ∑ H, ψ (pair Z H) := Finset.sum_congr rfl fun H _ => by rw [pair_comm]
      _ = 0 := this

noncomputable def fhat {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ)
    (H : Matrix (Fin n) (Fin n) F) : ℂ :=
  ∑ X, (g X : ℂ) * ψ (-(pair H X))

theorem conj_fhat {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ)
    (H : Matrix (Fin n) (Fin n) F) :
    conj (fhat ψ g H) = ∑ Y, (g Y : ℂ) * ψ (pair H Y) := by
  unfold fhat
  rw [map_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_conj, Complex.conj_conj]

theorem parseval_complex {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1)
    (g : Matrix (Fin n) (Fin n) F → ℝ) :
    ∑ H, fhat ψ g H * conj (fhat ψ g H) =
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) * ∑ X, ((g X : ℂ)) ^ 2 := by
  have h1 : ∀ H, fhat ψ g H * conj (fhat ψ g H) =
      ∑ X, ∑ Y, (g X : ℂ) * (g Y : ℂ) * ψ (pair H (Y - X)) := by
    intro H
    rw [conj_fhat, fhat, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    rw [pair_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ X, ∑ H, ∑ Y, (g X : ℂ) * (g Y : ℂ) * ψ (pair H (Y - X)) =
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) * (g X : ℂ) ^ 2 := by
    intro X
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_psi_pair ψ hψ, sub_eq_zero]
    simp [Finset.sum_ite_eq']
    ring
  simp_rw [h2, ← Finset.mul_sum]

theorem parseval {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1)
    (g : Matrix (Fin n) (Fin n) F → ℝ) :
    ∑ H, Complex.normSq (fhat ψ g H) =
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) * ∑ X, (g X) ^ 2 := by
  have h := parseval_complex ψ hψ g
  simp_rw [Complex.mul_conj] at h
  exact_mod_cast h

theorem fhat_zero {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ) :
    fhat ψ g 0 = ((∑ X, g X : ℝ) : ℂ) := by
  simp [fhat, pair_zero_left]

theorem unifVar_eq {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    unifVar g = (∑ x, g x ^ 2) / (Fintype.card α : ℝ) -
      ((∑ x, g x) / (Fintype.card α : ℝ)) ^ 2 := by
  unfold unifVar unifMean
  have hN : (Fintype.card α : ℝ) ≠ 0 := by positivity
  set m := (∑ x, g x) / (Fintype.card α : ℝ) with hm
  have : ∀ x, (g x - m) ^ 2 = g x ^ 2 - 2 * m * g x + m ^ 2 := fun x => by ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hm]
  field_simp
  ring

theorem unifVar_le_mean_sq {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    unifVar g ≤ (∑ x, g x ^ 2) / (Fintype.card α : ℝ) := by
  rw [unifVar_eq]; nlinarith [sq_nonneg ((∑ x, g x) / (Fintype.card α : ℝ))]

theorem var_fourier {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1)
    (g : Matrix (Fin n) (Fin n) F → ℝ) :
    (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 * unifVar g =
      ∑ H ∈ Finset.univ.erase 0, Complex.normSq (fhat ψ g H) := by
  have hp := parseval ψ hψ g
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), fhat_zero, Complex.normSq_ofReal] at hp
  rw [unifVar_eq]
  have hN : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

noncomputable def lam {n : ℕ} (ψ : AddChar F ℂ) (H : Matrix (Fin n) (Fin n) F) : ℂ :=
  (∑ p : (Fin n → F) × (Fin n → F), ψ (pair H (vecMulVec p.1 p.2))) /
    (Fintype.card ((Fin n → F) × (Fin n → F)) : ℂ)

theorem fhat_walk {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ)
    (H : Matrix (Fin n) (Fin n) F) :
    fhat ψ (rankOneWalk g) H = lam ψ H * fhat ψ g H := by
  have inner : ∀ A : Matrix (Fin n) (Fin n) F,
      ∑ X, (g (X + A) : ℂ) * ψ (-(pair H X)) = ψ (pair H A) * fhat ψ g H := by
    intro A
    rw [show ∑ X, (g (X + A) : ℂ) * ψ (-(pair H X)) =
        ∑ X, (fun Y => (g Y : ℂ) * ψ (-(pair H (Y - A)))) (Equiv.addRight A X) from
        Finset.sum_congr rfl fun X _ => by simp,
      Equiv.sum_comp (Equiv.addRight A) (fun Y => (g Y : ℂ) * ψ (-(pair H (Y - A))))]
    rw [fhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [pair_sub, neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  unfold fhat rankOneWalk unifMean lam
  push_cast
  simp_rw [Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, inner]
  rfl

def wv {n : ℕ} (H : Matrix (Fin n) (Fin n) F) (u : Fin n → F) : Fin n → F :=
  fun j => ∑ i, H i j * u i

theorem pair_vecMulVec {n : ℕ} (H : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    pair H (vecMulVec u v) = ∑ j, wv H u j * v j := by
  simp only [pair, wv, vecMulVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem lam_eq {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (H : Matrix (Fin n) (Fin n) F) :
    lam ψ H = (((Finset.univ.filter fun u => wv H u = 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ n : ℝ) := by
  unfold lam
  rw [Fintype.sum_prod_type]
  simp_rw [pair_vecMulVec, sum_psi_dot ψ hψ]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hq : (Fintype.card F : ℂ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this.ne'
  push_cast
  field_simp

theorem card_ker_mul_q {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (h : Fin n → F) (i0 : Fin n)
    (hi0 : h i0 ≠ 0) :
    Fintype.card F * (Finset.univ.filter fun u : Fin n → F => ∑ i, h i * u i = 0).card =
      Fintype.card F ^ n := by
  have key : ((Fintype.card F : ℂ)) *
      ((Finset.univ.filter fun u : Fin n → F => ∑ i, h i * u i = 0).card : ℂ) =
      ∑ u : Fin n → F, ∑ t : F, ψ (t * ∑ i, h i * u i) := by
    have e : ∀ u : Fin n → F, ∑ t : F, ψ (t * ∑ i, h i * u i) =
        if (∑ i, h i * u i) = 0 then (Fintype.card F : ℂ) else 0 := by
      intro u
      split_ifs with hu
      · simp [hu]
      · have hφ : LinearMap.mulRight F (∑ i, h i * u i) ≠ 0 := by
          intro hh
          have := LinearMap.congr_fun hh 1
          simp at this
          exact hu this
        simpa using sum_psi_lin ψ hψ _ hφ
    simp_rw [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have key2 : ∑ u : Fin n → F, ∑ t : F, ψ (t * ∑ i, h i * u i) =
      ((Fintype.card F : ℂ)) ^ n := by
    rw [Finset.sum_comm]
    have e : ∀ t : F, ∑ u : Fin n → F, ψ (t * ∑ i, h i * u i) =
        if t = 0 then ((Fintype.card F : ℂ)) ^ n else 0 := by
      intro t
      have e2 : ∀ u : Fin n → F, t * ∑ i, h i * u i = ∑ i, (fun i => t * h i) i * u i := by
        intro u; simp [Finset.mul_sum, mul_assoc]
      simp_rw [e2]
      rw [sum_psi_dot ψ hψ]
      have hiff : ((fun i => t * h i) = 0) ↔ t = 0 := by
        constructor
        · intro hh
          have := congr_fun hh i0
          simp at this
          tauto
        · intro ht; subst ht; funext i; simp
      by_cases ht : t = 0
      · rw [if_pos (hiff.2 ht), if_pos ht]; simp
      · rw [if_neg (fun hh => ht (hiff.1 hh)), if_neg ht]
    simp_rw [e]
    simp
  have := key.trans key2
  exact_mod_cast this

theorem lam_bound {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (H : Matrix (Fin n) (Fin n) F)
    (hH : H ≠ 0) :
    Complex.normSq (lam ψ H) ≤ ((Fintype.card F : ℝ) ^ 2)⁻¹ := by
  rw [lam_eq ψ hψ, Complex.normSq_ofReal]
  obtain ⟨i0, j0, hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hH (Matrix.ext hc)
  set q := Fintype.card F with hqdef
  have hq : (0 : ℝ) < q := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hsub : (Finset.univ.filter fun u => wv H u = 0).card ≤
      (Finset.univ.filter fun u : Fin n → F => ∑ i, (fun i => H i j0) i * u i = 0).card := by
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have := congr_fun hu j0
    simpa [wv] using this
  have hk := card_ker_mul_q ψ hψ (fun i => H i j0) i0 hij
  set c := (Finset.univ.filter fun u => wv H u = 0).card
  set c' := (Finset.univ.filter fun u : Fin n → F => ∑ i, (fun i => H i j0) i * u i = 0).card
  have hc : (c : ℝ) ≤ c' := by exact_mod_cast hsub
  have hk' : (q : ℝ) * c' = (q : ℝ) ^ n := by exact_mod_cast hk
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have h0 : (0 : ℝ) ≤ c / (q : ℝ) ^ n := by positivity
  have h1 : (c : ℝ) / (q : ℝ) ^ n ≤ 1 / q := by
    rw [div_le_div_iff₀ hqn hq]
    nlinarith
  have h2 : ((c : ℝ) / (q : ℝ) ^ n) * ((c : ℝ) / (q : ℝ) ^ n) ≤ (1 / q) * (1 / q) :=
    mul_le_mul h1 h1 h0 (by positivity)
  calc ((c : ℝ) / (q : ℝ) ^ n) * ((c : ℝ) / (q : ℝ) ^ n) ≤ (1 / q) * (1 / q) := h2
    _ = ((q : ℝ) ^ 2)⁻¹ := by field_simp

theorem var_walk_le {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) :
    unifVar (rankOneWalk g) ≤ ((Fintype.card F : ℝ) ^ 2)⁻¹ * unifVar g := by
  obtain ⟨ψ, hψ⟩ := exists_psi (F := F)
  have hN : (0 : ℝ) < (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 := by positivity
  have e1 := var_fourier ψ hψ (rankOneWalk g)
  have e2 := var_fourier ψ hψ g
  have key : ∑ H ∈ Finset.univ.erase 0, Complex.normSq (fhat ψ (rankOneWalk g) H) ≤
      ((Fintype.card F : ℝ) ^ 2)⁻¹ * ∑ H ∈ Finset.univ.erase 0, Complex.normSq (fhat ψ g H) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro H hH
    rw [fhat_walk, Complex.normSq_mul]
    exact mul_le_mul_of_nonneg_right (lam_bound ψ hψ H (Finset.ne_of_mem_erase hH))
      (Complex.normSq_nonneg _)
  rw [← e1, ← e2] at key
  have : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 * unifVar (rankOneWalk g) ≤
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 *
        (((Fintype.card F : ℝ) ^ 2)⁻¹ * unifVar g) := by linarith
  exact le_of_mul_le_mul_left this hN

theorem var_iterate_walk_le {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) (r : ℕ) :
    unifVar ((rankOneWalk (F := F) (n := n))^[r] g) ≤
      ((Fintype.card F : ℝ) ^ (2 * r))⁻¹ * unifVar g := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine (var_walk_le _).trans ?_
    have hq : (0 : ℝ) < ((Fintype.card F : ℝ) ^ 2)⁻¹ := by positivity
    calc ((Fintype.card F : ℝ) ^ 2)⁻¹ * unifVar ((rankOneWalk (F := F) (n := n))^[r] g)
        ≤ ((Fintype.card F : ℝ) ^ 2)⁻¹ * (((Fintype.card F : ℝ) ^ (2 * r))⁻¹ * unifVar g) :=
          mul_le_mul_of_nonneg_left ih hq.le
      _ = ((Fintype.card F : ℝ) ^ (2 * (r + 1)))⁻¹ * unifVar g := by
          rw [← mul_assoc, ← mul_inv, ← pow_add]; ring_nf

theorem mean_walk {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) :
    unifMean (rankOneWalk g) = unifMean g := by
  unfold unifMean rankOneWalk unifMean
  congr 1
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ p : (Fin n → F) × (Fin n → F),
      ∑ X, g (X + vecMulVec p.1 p.2) = ∑ X, g X := fun p =>
    Equiv.sum_comp (Equiv.addRight (vecMulVec p.1 p.2)) g
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card ((Fin n → F) × (Fin n → F)) := by positivity
  field_simp

theorem mean_iterate_walk {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) (r : ℕ) :
    unifMean ((rankOneWalk (F := F) (n := n))^[r] g) = unifMean g := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', mean_walk, ih]

theorem unifVar_le_of_unit {n : ℕ} (f : Matrix (Fin n) (Fin n) F → ℝ)
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) : unifVar f ≤ unifMean f := by
  refine (unifVar_le_mean_sq f).trans ?_
  unfold unifMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro X _
  nlinarith [hf X]

end ZamirInversion581.Mult.F24

open ZamirInversion581.Mult in
theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (f : Matrix (Fin n) (Fin n) F → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (α : ℝ) (hα : unifMean f = α) (r : ℕ) :
    unifVar ((rankOneWalk (F := F) (n := n))^[r] f) ≤
      ((Fintype.card F : ℝ) ^ (2 * r))⁻¹ * α := by
  subst hα
  exact (F24.var_iterate_walk_le f r).trans
    (mul_le_mul_of_nonneg_left (F24.unifVar_le_of_unit f hf) (by positivity))
