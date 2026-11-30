-- Prove2me | solution 1 for LefebvreVariations.burau_four_kernel_le_commutator
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-30T13:48:27.107495+00:00
-- url     : https://prove2.me/submissions/efa8dfc5-df03-49b2-8020-906ffcec3fed

import Mathlib
import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau

set_option autoImplicit false

open BraidsLinksMCG BurauFaithful LaurentPolynomial Matrix

namespace BurauAux

/-- The exponent sum `B_n → ℤ`. -/
noncomputable def expHom (n : ℕ) : ArtinBraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    simp only [braidRels, Set.mem_union] at hr
    rcases hr with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      group)

theorem expHom_sigma (n : ℕ) (i : Fin (n - 1)) :
    expHom n (sigma i) = Multiplicative.ofAdd (1 : ℤ) :=
  PresentedGroup.toGroup.of _

/-- The determinant of a Burau generator. -/
theorem det_burauMatrix {n : ℕ} (i : Fin (n - 1)) :
    (burauMatrix i : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -T 1 := by
  unfold burauMatrix burauQ
  rw [vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow, dot_burau_self]
  ring

/-- Evaluation at `t = 2`. -/
noncomputable def ev : LaurentPolynomial ℤ →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)

theorem ev_T_one : ev (T 1) = 2 := by
  simp [ev]

/-- The determinant of the Burau representation, evaluated at `t = 2`. -/
noncomputable def D (n : ℕ) : ArtinBraidGroup n →* ℚˣ :=
  ((Units.map ev.toMonoidHom).comp Matrix.GeneralLinearGroup.det).comp (burauRep n)

theorem D_sigma (n : ℕ) (i : Fin (n - 1)) : ((D n (sigma i) : ℚˣ) : ℚ) = -2 := by
  have h1 : burauRep n (sigma i) = burauGen i := PresentedGroup.toGroup.of _
  show ev ((burauRep n (sigma i) : GL (Fin n) (LaurentPolynomial ℤ)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -2
  rw [h1]
  show ev (burauMatrix i : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -2
  rw [det_burauMatrix, map_neg, ev_T_one]

/-- The unit `-2`. -/
noncomputable def u : ℚˣ := Units.mk0 (-2 : ℚ) (by norm_num)

theorem D_eq (n : ℕ) : D n = (zpowersHom ℚˣ u).comp (expHom n) := by
  refine PresentedGroup.ext fun i => ?_
  apply Units.ext
  show ((D n (sigma i) : ℚˣ) : ℚ) = ((zpowersHom ℚˣ u (expHom n (sigma i)) : ℚˣ) : ℚ)
  rw [D_sigma, expHom_sigma]
  simp [u]

theorem neg_two_pow_ne_one (m : ℕ) (hm : m ≠ 0) : (-2 : ℚ) ^ m ≠ 1 := by
  intro h
  have h1 : |(-2 : ℚ) ^ m| = 1 := by rw [h, abs_one]
  rw [abs_pow] at h1
  have h2 : |(-2 : ℚ)| = 2 := by norm_num
  rw [h2] at h1
  have h3 : (1 : ℚ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm
  linarith

theorem neg_two_zpow (k : ℤ) (h : (-2 : ℚ) ^ k = 1) : k = 0 := by
  rcases k with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at h
    by_contra hne
    exact neg_two_pow_ne_one m (by simpa using hne) h
  · rw [zpow_negSucc, inv_eq_one] at h
    exact absurd h (neg_two_pow_ne_one (m + 1) (Nat.succ_ne_zero m))

/-- A braid in the kernel of the Burau representation has exponent sum zero. -/
theorem exp_zero (n : ℕ) (x : ArtinBraidGroup n) (hx : burauRep n x = 1) :
    Multiplicative.toAdd (expHom n x) = 0 := by
  have h1 : D n x = 1 := by
    simp [D, hx]
  rw [D_eq] at h1
  have h2 := congrArg (fun v : ℚˣ => (v : ℚ)) h1
  simp [u] at h2
  exact neg_two_zpow _ h2

/-- The braid relation in the group. -/
theorem braid {n : ℕ} (i j : Fin (n - 1)) (h : (j : ℕ) = (i : ℕ) + 1) :
    (sigma i : ArtinBraidGroup n) * sigma j * sigma i = sigma j * sigma i * sigma j := by
  have hmem : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels n :=
    Or.inr ⟨i, j, h, rfl⟩
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.1 h1

/-- In the abelianization, adjacent generators coincide. -/
theorem ab_adj {n : ℕ} (i j : Fin (n - 1)) (h : (j : ℕ) = (i : ℕ) + 1) :
    (Abelianization.of (sigma i : ArtinBraidGroup n)) = Abelianization.of (sigma j) := by
  have h1 := congrArg (Abelianization.of (G := ArtinBraidGroup n)) (braid i j h)
  simp only [map_mul] at h1
  set a := Abelianization.of (sigma i : ArtinBraidGroup n)
  set b := Abelianization.of (sigma j : ArtinBraidGroup n)
  have h3 : a * (a * b) = b * (a * b) := by
    calc a * (a * b) = a * b * a := by ac_rfl
      _ = b * a * b := h1
      _ = b * (a * b) := by ac_rfl
  exact mul_right_cancel h3

theorem ab_sigma (i : Fin (4 - 1)) :
    (Abelianization.of (sigma i : ArtinBraidGroup 4)) =
      Abelianization.of (sigma (⟨0, by norm_num⟩ : Fin (4 - 1)) : ArtinBraidGroup 4) := by
  obtain ⟨k, hk⟩ := i
  have hk3 : k < 3 := hk
  have h01 := ab_adj (n := 4) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ rfl
  have h12 := ab_adj (n := 4) ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ rfl
  interval_cases k
  · rfl
  · exact h01.symm
  · exact (h01.trans h12).symm

theorem ab_eq : (Abelianization.of : ArtinBraidGroup 4 →* Abelianization (ArtinBraidGroup 4)) =
    (zpowersHom (Abelianization (ArtinBraidGroup 4))
      (Abelianization.of (sigma (⟨0, by norm_num⟩ : Fin (4 - 1)) : ArtinBraidGroup 4))).comp
        (expHom 4) := by
  refine PresentedGroup.ext fun i => ?_
  show Abelianization.of (sigma i : ArtinBraidGroup 4) =
    zpowersHom (Abelianization (ArtinBraidGroup 4))
      (Abelianization.of (sigma (⟨0, by norm_num⟩ : Fin (4 - 1)) : ArtinBraidGroup 4))
      (expHom 4 (sigma i))
  rw [ab_sigma i, expHom_sigma]
  simp

end BurauAux

open BurauAux in
theorem solution (x : BraidsLinksMCG.ArtinBraidGroup 4)
    (hx : BurauFaithful.burauRep 4 x = 1) :
    x ∈ commutator (BraidsLinksMCG.ArtinBraidGroup 4) := by
  have h0 := exp_zero 4 x hx
  have h1 : Abelianization.of x = 1 := by
    rw [ab_eq, MonoidHom.comp_apply, zpowersHom_apply, h0, zpow_zero]
  rw [← Abelianization.ker_of]
  exact h1


