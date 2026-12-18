-- Prove2me | solution 1 for RealQT.corollary_A_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:16:36.529353+00:00
-- url     : https://prove2.me/submissions/ea702667-b664-4ed6-88a7-627a3bd8717f

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7

set_option autoImplicit false

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace A13Aux

/-- `ι(b) = i^b`. -/
noncomputable def iota (b : Fin 2) : ℂ := if b = 1 then Complex.I else 1

/-- `μ(c) = i^{|c|}`. -/
noncomputable def mu {F : Type*} [Fintype F] (c : F → Fin 2) : ℂ := ∏ i, iota (c i)

lemma iota_conj_mul (b : Fin 2) : starRingEnd ℂ (iota b) * iota b = 1 := by
  fin_cases b <;> simp [iota, Complex.conj_I]

lemma I2_eq (a b : Fin 2) : I2 a b = (starRingEnd ℂ (iota a) * iota b).re := by
  fin_cases a <;> fin_cases b <;> simp [I2, iota, Complex.conj_I]

lemma J2_eq (a b : Fin 2) : J2 a b = (Complex.I * (starRingEnd ℂ (iota a) * iota b)).re := by
  fin_cases a <;> fin_cases b <;> simp [J2, iota, Complex.conj_I]

lemma mu_snoc {m : ℕ} (x : Fin (m + 1) → Fin 2) :
    mu x = mu (Fin.init x) * iota (x (Fin.last m)) := by
  unfold mu
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Closed form of `Ī⁽ᴺ⁾` and `J̄⁽ᴺ⁾`. -/
lemma IJbar_closed (N : ℕ) (hN : 1 ≤ N) (x y : Fin N → Fin 2) :
    Ibar N x y = (1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu x) * mu y).re ∧
    Jbar N x y = (1 / 2 : ℝ) ^ (N - 1) * (Complex.I * (starRingEnd ℂ (mu x) * mu y)).re := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hx : mu x = iota (x 0) := by simp [mu]
    have hy : mu y = iota (y 0) := by simp [mu]
    rw [hx, hy]
    refine ⟨?_, ?_⟩
    · show I2 (x 0) (y 0) = _
      rw [I2_eq]; simp
    · show J2 (x 0) (y 0) = _
      rw [J2_eq]; simp
  | succ m hm ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hI : Ibar (m' + 1 + 1) x y = (1 / 2 : ℝ) *
        (Ibar (m' + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
         Jbar (m' + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    have hJ : Jbar (m' + 1 + 1) x y = (1 / 2 : ℝ) *
        (Jbar (m' + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
         Ibar (m' + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    obtain ⟨ih1, ih2⟩ := ih (Fin.init x) (Fin.init y)
    rw [hI, hJ, ih1, ih2, I2_eq, J2_eq, mu_snoc x, mu_snoc y]
    simp only [Nat.add_sub_cancel]
    set u := starRingEnd ℂ (mu (Fin.init x)) * mu (Fin.init y)
    set v := starRingEnd ℂ (iota (x (Fin.last (m' + 1)))) * iota (y (Fin.last (m' + 1)))
    have e : starRingEnd ℂ (mu (Fin.init x) * iota (x (Fin.last (m' + 1)))) *
        (mu (Fin.init y) * iota (y (Fin.last (m' + 1)))) = u * v := by
      rw [map_mul]; ring
    rw [e]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    constructor <;> ring

/-- The closed form on folds labelled by a linearly ordered set. -/
lemma IJbarOn_closed (F : Type*) [Fintype F] [LinearOrder F] (hF : 1 ≤ Fintype.card F)
    (a a' : F → Fin 2) :
    IbarOn F a a' = (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu a').re ∧
    JbarOn F a a' = (1 / 2 : ℝ) ^ (Fintype.card F - 1) *
      (Complex.I * (starRingEnd ℂ (mu a) * mu a')).re := by
  have hmu : ∀ c : F → Fin 2,
      mu ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm c) = mu c := by
    intro c
    unfold mu
    exact (orderEnum F).prod_comp (fun i => iota (c i))
  have h := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [hmu, hmu] at h
  exact h

end A13Aux

namespace A13Aux

lemma pw_symm_apply (F : Type*) [Fintype F] [LinearOrder F] (κ : F → Type*) (a : F → Fin 2)
    (x : ∀ i, κ i) :
    (pwEquiv F κ).symm (phaseSplit F κ (a, x)) =
      ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a, x) := by
  rw [Equiv.symm_apply_eq]
  show phaseSplit F κ (a, x) = phaseSplit F κ
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2)))
      ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a), x)
  rw [Equiv.apply_symm_apply]

lemma mu_arrow (F : Type*) [Fintype F] [LinearOrder F] (c : F → Fin 2) :
    mu ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm c) = mu c := by
  unfold mu
  exact (orderEnum F).prod_comp (fun i => iota (c i))

/-- Closed form of `Γ̄` in the party-wise layout. -/
lemma nGammaPW_apply {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    (hF : 1 ≤ Fintype.card F) (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (a a' : F → Fin 2)
    (x y : ∀ i, κ i) :
    nGammaPW A (phaseSplit F κ (a, x)) (phaseSplit F κ (a', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (A x y * (starRingEnd ℂ (mu a) * mu a')).re := by
  unfold nGammaPW
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pw_symm_apply, pw_symm_apply]
  unfold nGamma
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  obtain ⟨h1, h2⟩ := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [h1, h2, mu_arrow, mu_arrow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- Closed form of `Ī ⊗ 1` in the party-wise layout. -/
lemma IbarPW_apply {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (hF : 1 ≤ Fintype.card F) (a a' : F → Fin 2) (x y : ∀ i, κ i) :
    IbarPW F κ (phaseSplit F κ (a, x)) (phaseSplit F κ (a', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu a').re *
        (if x = y then 1 else 0) := by
  unfold IbarPW
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pw_symm_apply, pw_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨h1, _⟩ := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [h1, mu_arrow, mu_arrow]

lemma prod_sum_univ'' {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {R : Type*} [CommSemiring R]
    (f : ∀ i, β i → R) :
    ∏ i, ∑ j, f i j = ∑ x : ∀ i, β i, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum]
  simp

lemma sum_mu_sq (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] :
    ∑ c : F → Fin 2, mu c * mu c = 0 := by
  have h : ∀ c : F → Fin 2, mu c * mu c = ∏ i, (iota (c i) * iota (c i)) := by
    intro c; unfold mu; rw [← Finset.prod_mul_distrib]
  simp only [h]
  rw [← prod_sum_univ'' (fun (_ : F) (b : Fin 2) => iota b * iota b)]
  have h0 : ∑ b : Fin 2, iota b * iota b = 0 := by
    simp [Fin.sum_univ_two, iota]
  rw [h0]
  obtain ⟨i⟩ := ‹Nonempty F›
  exact Finset.prod_eq_zero (Finset.mem_univ i) rfl

lemma sum_normSq_mu (F : Type*) [Fintype F] [DecidableEq F] :
    ∑ c : F → Fin 2, starRingEnd ℂ (mu c) * mu c = 2 ^ Fintype.card F := by
  have h : ∀ c : F → Fin 2, starRingEnd ℂ (mu c) * mu c = 1 := by
    intro c
    unfold mu
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => iota_conj_mul (c i)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The key sum: `Σ_c μ(c) · 2^{1-N} Re(z conj(μ c) w) = z w`. -/
lemma key_sum (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (z w : ℂ) :
    ∑ c : F → Fin 2, mu c *
      (((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (z * (starRingEnd ℂ (mu c) * w)).re : ℝ) : ℂ) =
      z * w := by
  have hre : ∀ u : ℂ, ((u.re : ℝ) : ℂ) = (u + starRingEnd ℂ u) / 2 := by
    intro u; rw [Complex.re_eq_add_conj]
  have hN : 1 ≤ Fintype.card F := Fintype.card_pos
  have expand : ∀ c : F → Fin 2, mu c *
      (((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (z * (starRingEnd ℂ (mu c) * w)).re : ℝ) : ℂ) =
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 *
        (z * w * (starRingEnd ℂ (mu c) * mu c) + starRingEnd ℂ (z * w) * (mu c * mu c)) := by
    intro c
    push_cast
    rw [hre]
    simp only [map_mul, Complex.conj_conj]
    ring
  simp only [expand]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_normSq_mu, sum_mu_sq, mul_zero, add_zero]
  have h2r : (1 / 2 : ℝ) ^ (Fintype.card F - 1) / 2 * 2 ^ Fintype.card F = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨Fintype.card F - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    calc (1 / 2 : ℝ) ^ k / 2 * (2 ^ k * 2) = (1 / 2 : ℝ) ^ k * 2 ^ k := by ring
      _ = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (2 : ℂ) ^ Fintype.card F = 1 := by
    exact_mod_cast h2r
  calc ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (z * w * 2 ^ Fintype.card F)
      = z * w * (((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (2 : ℂ) ^ Fintype.card F) := by
        ring
    _ = z * w := by rw [h2, mul_one]

end A13Aux

namespace A13Aux

variable {n m : ℕ}

/-- Regrouping the phase coordinates into the blocks of `b`. -/
def bEquiv2 (b : Fin n → Fin m) :
    (Fin n → Fin 2) ≃ (∀ t, ({i // b i = t} → Fin 2)) where
  toFun u t := fun i => u i.1
  invFun W i := W (b i) ⟨i, rfl⟩
  left_inv u := rfl
  right_inv W := by
    funext t i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma restrict_symm2 (b : Fin n → Fin m) (W : ∀ t, ({i // b i = t} → Fin 2)) (t : Fin m) :
    (fun i : {i // b i = t} => (bEquiv2 b).symm W i.1) = W t :=
  congrFun ((bEquiv2 b).apply_symm_apply W) t

lemma mu_blocks (b : Fin n → Fin m) (c : Fin n → Fin 2) :
    mu c = ∏ t, mu (fun i : {i // b i = t} => c i.1) := by
  unfold mu
  exact (Fintype.prod_fiberwise b (fun i => iota (c i))).symm

lemma sum_blocks {R : Type*} [CommSemiring R] (b : Fin n → Fin m)
    (g : ∀ t, ({i // b i = t} → Fin 2) → R) :
    ∑ c : Fin n → Fin 2, ∏ t, g t (fun i : {i // b i = t} => c i.1) =
      ∏ t, ∑ d : {i // b i = t} → Fin 2, g t d := by
  rw [← (bEquiv2 b).symm.sum_comp]
  simp only [restrict_symm2]
  exact (prod_sum_univ'' g).symm

/-- Absorption on the right: `rep(Z) Ī = rep(Z)` in closed form. -/
lemma right_absorb (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (Z : ℂ)
    (a a' : F → Fin 2) :
    ∑ c : F → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card F - 1) *
        (Z * (starRingEnd ℂ (mu a) * mu c)).re) *
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu c) * mu a').re) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (Z * (starRingEnd ℂ (mu a) * mu a')).re := by
  set N := Fintype.card F
  have hterm : ∀ c : F → Fin 2, ((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu a) * mu c)).re) *
      ((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re) =
      ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (1 * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ))).re := by
    intro c
    rw [one_mul, show ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re : ℝ)) : ℂ))) =
        (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu c)) *
          ((((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re : ℝ)) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, key_sum F 1 (mu a')]
  rw [show (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) * (1 * mu a') =
    (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu a')) by ring,
    Complex.re_ofReal_mul]

/-- The block phase identity, left multiplication: `Ī (⊗_t rep(z_t)) = rep(∏ z_t)`. -/
lemma left_block (b : Fin n → Fin m) (hb : Function.Surjective b) (z : Fin m → ℂ)
    (a c' : Fin n → Fin 2) :
    ∑ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) *
      ∏ t, ((1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
        (z t * (starRingEnd ℂ (mu (fun i : {i // b i = t} => c i.1)) *
          mu (fun i : {i // b i = t} => c' i.1))).re) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')).re := by
  set Y : ∀ t, ({i // b i = t} → Fin 2) → ℝ := fun t d =>
    (1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
      (z t * (starRingEnd ℂ (mu d) * mu (fun i : {i // b i = t} => c' i.1))).re with hY
  change ∑ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) * ∏ t, Y t (fun i : {i // b i = t} => c i.1) = _
  have hterm : ∀ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) * ∏ t, Y t (fun i : {i // b i = t} => c i.1) =
      ((((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        ∏ t, (mu (fun i : {i // b i = t} => c i.1) *
          ((Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ))).re := by
    intro c
    have e1 : ∏ t, (mu (fun i : {i // b i = t} => c i.1) *
        ((Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ)) =
        mu c * ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ) := by
      rw [Finset.prod_mul_distrib, ← mu_blocks b c, Complex.ofReal_prod]
    rw [e1, show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        (mu c * ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * (starRingEnd ℂ (mu a) * mu c) *
          ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum,
    sum_blocks b (fun t d => mu d * ((Y t d : ℝ) : ℂ))]
  have hkey : ∀ t, ∑ d : {i // b i = t} → Fin 2, mu d * ((Y t d : ℝ) : ℂ) =
      z t * mu (fun i : {i // b i = t} => c' i.1) := by
    intro t
    haveI : Nonempty {i // b i = t} := by
      obtain ⟨i, hi⟩ := hb t
      exact ⟨⟨i, hi⟩⟩
    exact key_sum {i // b i = t} (z t) _
  simp only [hkey]
  rw [Finset.prod_mul_distrib, ← mu_blocks,
    show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
      ((∏ t, z t) * mu c') =
      (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) *
        ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')) by ring,
    Complex.re_ofReal_mul]

end A13Aux

namespace A13Aux

/-- The block phase identity: `Γ̄(⊗_K F_t) = Ī (⊗_K Γ̄(F_t)) Ī` in the party-wise layout. -/
lemma block_identity {n m : ℕ} (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin m) (hb : Function.Surjective b)
    (F : ∀ t, Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℂ) :
    nGammaPW (blockKron b F) = rprodBlocks b (fun t => nGammaPW (F t)) := by
  unfold rprodBlocks
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  set ps := phaseSplit (Fin n) κ with hps
  ext u v
  obtain ⟨⟨a, x⟩, rfl⟩ := ps.surjective u
  obtain ⟨⟨a', y⟩, rfl⟩ := ps.surjective v
  have hIP : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i), IbarPW (Fin n) κ (ps (c, x1)) (ps (c', y1)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (starRingEnd ℂ (mu c) * mu c').re *
        (if x1 = y1 then 1 else 0) := fun c c' x1 y1 => IbarPW_apply hn' c c' x1 y1
  set z : Fin m → ℂ := fun t => F t (fun i => x i.1) (fun i => y i.1) with hz
  have hB : ∀ c c' : Fin n → Fin 2,
      blockKron b (fun t => nGammaPW (F t)) (ps (c, x)) (ps (c', y)) =
        ∏ t, ((1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
          (z t * (starRingEnd ℂ (mu (fun i : {i // b i = t} => c i.1)) *
            mu (fun i : {i // b i = t} => c' i.1))).re) := by
    intro c c'
    simp only [blockKron, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    haveI : Nonempty {i // b i = t} := by
      obtain ⟨i, hi⟩ := hb t
      exact ⟨⟨i, hi⟩⟩
    have ht : 1 ≤ Fintype.card {i // b i = t} := Fintype.card_pos
    exact nGammaPW_apply ht (F t) (fun i => c i.1) (fun i => c' i.1) (fun i => x i.1)
      (fun i => y i.1)
  have hL : ∀ c' : Fin n → Fin 2,
      (IbarPW (Fin n) κ * blockKron (κ := fun i => Fin 2 × κ i) b (fun t => nGammaPW (F t)))
        (ps (a, x)) (ps (c', y)) =
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
          ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')).re := by
    intro c'
    rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
    simp only [hIP, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [hB]
    exact left_block b hb z a c'
  rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
  simp only [hIP, hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [right_absorb (Fin n) (∏ t, z t) a a', nGammaPW_apply hn']
  rfl

end A13Aux

namespace A13Aux

lemma trace_submatrix_equiv' {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (M : Matrix β β R) (e : α ≃ β) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

lemma nGammaPW_psd {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F)
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hA : A.PosSemidef) : (nGammaPW A).PosSemidef := by
  unfold nGammaPW
  rw [Matrix.reindex_apply]
  exact ((proposition_A_7 _ hF).2.2.2.1 A hA).submatrix _

lemma nGammaPW_trace {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F)
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hA : A.IsHermitian) :
    (nGammaPW A).trace = 2 * A.trace.re := by
  unfold nGammaPW
  rw [Matrix.reindex_apply, trace_submatrix_equiv']
  have h := (proposition_A_7 _ hF).2.2.2.2.2.1 A hA
  rw [h, Complex.ofReal_re]
  ring

lemma blockKron_smul' {n p : ℕ} {κ : Fin n → Type*} {R : Type*} [CommSemiring R]
    (b : Fin n → Fin p) (c : Fin p → R)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    blockKron b (fun s => c s • M s) = (∏ s, c s) • blockKron b M := by
  ext u v
  simp only [blockKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma blockKron_conjTranspose' {n p : ℕ} {κ : Fin n → Type*} (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) :
    (blockKron b M)ᴴ = blockKron b (fun s => (M s)ᴴ) := by
  ext u v
  simp only [Matrix.conjTranspose_apply, blockKron, Matrix.of_apply, star_prod]

lemma card_block_pos {n p : ℕ} (b : Fin n → Fin p) (hb : Function.Surjective b) (s : Fin p) :
    1 ≤ Fintype.card {i // b i = s} := by
  haveI : Nonempty {i // b i = s} := by
    obtain ⟨i, hi⟩ := hb s
    exact ⟨⟨i, hi⟩⟩
  exact Fintype.card_pos

end A13Aux

open A13Aux in
theorem solution (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM) :
    (∀ ρs : ∀ s, Matrix (BlockSpace κ bS s) (BlockSpace κ bS s) ℂ, (∀ s, IsDensity (ρs s)) →
      (∀ s, IsDensity ((1 / 2 : ℝ) • nGammaPW (ρs s))) ∧
      (1 / 2 : ℝ) • nGammaPW (blockKron bS ρs) =
        (2 : ℝ) ^ (p - 1) • rprodBlocks bS (fun s => (1 / 2 : ℝ) • nGammaPW (ρs s))) ∧
    (∀ F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ,
      nGammaPW (blockKron bM F) = rprodBlocks bM (fun t => nGammaPW (F t)) ∧
      ((∀ t, IsEffect (F t)) → ∀ t, (nGammaPW (F t)).PosSemidef)) ∧
    (∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
      IsDensity ρ → (∀ t, (F t).IsHermitian) →
      (ρ * blockKron bM F).trace.re =
        ((1 / 2 : ℝ) • nGammaPW ρ * nGammaPW (blockKron bM F)).trace) := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  refine ⟨fun ρs hρs => ⟨fun s => ⟨?_, ?_⟩, ?_⟩, fun F => ⟨block_identity hn κ bM hbM F,
    fun hE t => nGammaPW_psd (card_block_pos bM hbM t) (F t) (hE t).1⟩, ?_⟩
  · exact (nGammaPW_psd (card_block_pos bS hbS s) (ρs s) (hρs s).1).smul (by norm_num)
  · have h : (nGammaPW (ρs s)).trace = 2 * (ρs s).trace.re :=
      nGammaPW_trace (card_block_pos bS hbS s) (ρs s) (hρs s).1.1
    rw [Matrix.trace_smul, smul_eq_mul, h, (hρs s).2, Complex.one_re]
    norm_num
  · have hp : 1 ≤ p := by
      have := (bS ⟨0, hn⟩).isLt
      omega
    unfold rprodBlocks
    rw [blockKron_smul' bS (fun _ => (1 / 2 : ℝ)), Matrix.mul_smul, Matrix.smul_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
    have hb := block_identity hn κ bS hbS ρs
    unfold rprodBlocks at hb
    rw [← hb]
    have hs : (2 : ℝ) ^ (p - 1) * (1 / 2) ^ p = 1 / 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hs]
  · intro ρ F hρ hF
    have hMH : (blockKron bM F).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [blockKron_conjTranspose']
      congr 1
      funext t
      exact (hF t).eq
    have h7 := (proposition_A_7 (Fintype.card (Fin n)) hn').2.2.2.2.2.2 ρ (blockKron bM F)
      hρ.1.1 hMH
    have hT : (nGamma (Fintype.card (Fin n)) ρ)ᵀ = nGamma (Fintype.card (Fin n)) ρ := by
      rw [← (proposition_A_7 (Fintype.card (Fin n)) hn').2.2.1 ρ, hρ.1.1.eq]
    rw [hρ.1.1.eq, hT] at h7
    rw [h7, Complex.ofReal_re, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    unfold nGammaPW
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      trace_submatrix_equiv']
    ring
