-- Prove2me | solution 1 for ZSZLPCodes.eq40_zx_duality
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:18:15.572498+00:00
-- url     : https://prove2.me/submissions/99cbfcc8-0a2c-447e-8e89-d83d11940d87

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
import Definitions.hex_19.hex_f3.Def_ZSZLPCodes_AutomorphismFold

open ZSZLPCodes

namespace P2M_9f20bdd9

variable {G : Type*} [Group G]

/-- Coefficients of the antipode: `p̄_g = p_{g⁻¹}`. -/
lemma coeff_antipode (p : GA G) (g : G) : (antipode p).coeff g = p.coeff g⁻¹ := by
  unfold antipode MonoidAlgebra.mapDomain
  rw [MonoidAlgebra.coeff_ofCoeff]
  conv_lhs => rw [← inv_inv g]
  exact Finsupp.mapDomain_apply inv_injective _ _

/-- Coefficients of `ϕ(p)`: `ϕ(p)_g = p_{ϕ⁻¹ g}`. -/
lemma coeff_mapAut (ϕ : G ≃* G) (p : GA G) (g : G) :
    (mapAut ϕ p).coeff g = p.coeff (ϕ.symm g) := by
  unfold mapAut MonoidAlgebra.mapDomain
  rw [MonoidAlgebra.coeff_ofCoeff]
  conv_lhs => rw [← ϕ.apply_symm_apply g]
  exact Finsupp.mapDomain_apply ϕ.injective _ _

lemma coeff_foldSeed (ϕ : G ≃* G) (p : GA G) (g : G) :
    (foldSeed ϕ p).coeff g = p.coeff (ϕ.symm g)⁻¹ := by
  unfold foldSeed
  rw [coeff_mapAut, coeff_antipode]

lemma theta_inv (ϕ : G ≃* G) (g : G) : theta ϕ (ϕ.symm g)⁻¹ = g := by
  simp [theta]

lemma eq_of_theta (ϕ : G ≃* G) {g x : G} (h : g = theta ϕ x) : x = (ϕ.symm g)⁻¹ := by
  subst h
  simp [theta]

variable [Fintype G]

lemma Ptheta_mul {m : Type*} (ϕ : G ≃* G) (M : Matrix G m (ZMod 2)) (g : G) (c : m) :
    (Ptheta ϕ * M) g c = M (ϕ.symm g)⁻¹ c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (ϕ.symm g)⁻¹]
  · simp [Ptheta, theta_inv]
  · intro x hx
    have : g ≠ theta ϕ x := fun e => hx (eq_of_theta ϕ e)
    simp [Ptheta, this]

lemma mul_PthetaT {m : Type*} (ϕ : G ≃* G) (M : Matrix m G (ZMod 2)) (r : m) (h : G) :
    (M * (Ptheta ϕ).transpose) r h = M r (ϕ.symm h)⁻¹ := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (ϕ.symm h)⁻¹]
  · simp [Ptheta, theta_inv]
  · intro x hx
    have : h ≠ theta ϕ x := fun e => hx (eq_of_theta ϕ e)
    simp [Ptheta, this]

lemma Ptheta_inv [DecidableEq G] (ϕ : G ≃* G) : (Ptheta ϕ)⁻¹ = (Ptheta ϕ).transpose := by
  apply Matrix.inv_eq_right_inv
  ext g h
  rw [Ptheta_mul]
  simp only [Matrix.transpose_apply, Matrix.one_apply]
  unfold Ptheta
  rw [theta_inv]
  by_cases hgh : g = h
  · subst hgh
    simp
  · simp [hgh, Ne.symm hgh]

lemma blockDiag_mul {k : ℕ} {m : Type*} (ϕ : G ≃* G) (M : Matrix (Fin k × G) m (ZMod 2))
    (i : Fin k) (g : G) (c : m) :
    (blockDiag k (Ptheta ϕ) * M) (i, g) c = M (i, (ϕ.symm g)⁻¹) c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i, (ϕ.symm g)⁻¹)]
  · simp [blockDiag, Ptheta, theta_inv]
  · rintro ⟨j, x⟩ hx
    by_cases hij : i = j
    · subst hij
      have : g ≠ theta ϕ x := fun e => hx (by rw [← eq_of_theta ϕ e])
      simp [blockDiag, Ptheta, this]
    · simp [blockDiag, hij]

lemma mul_blockDiag {k : ℕ} {m : Type*} (ϕ : G ≃* G) (M : Matrix m (Fin k × G) (ZMod 2))
    (r : m) (j : Fin k) (h : G) :
    (M * blockDiag k (Ptheta ϕ)) r (j, h) = M r (j, theta ϕ h) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j, theta ϕ h)]
  · simp [blockDiag, Ptheta]
  · rintro ⟨i, x⟩ hx
    by_cases hij : i = j
    · subst hij
      have : x ≠ theta ϕ h := fun e => hx (by rw [e])
      simp [blockDiag, Ptheta, this]
    · simp [blockDiag, hij]

omit [Group G] in
lemma mul_Pi23 {m : Type*} (M : Matrix m (Fin 5 × G) (ZMod 2)) (r : m) (j : Fin 5) (h : G) :
    (M * Pi23 (G := G)) r (j, h) = M r (Equiv.swap (1 : Fin 5) 2 j, h) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Equiv.swap (1 : Fin 5) 2 j, h)]
  · simp [Pi23]
  · rintro ⟨i, x⟩ hx
    have : ¬ (x = h ∧ i = Equiv.swap (1 : Fin 5) 2 j) := by
      rintro ⟨rfl, rfl⟩
      exact hx rfl
    simp only [Pi23]
    rw [if_neg this, mul_zero]

end P2M_9f20bdd9

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] (ϕ : G ≃* G) :
    (∀ p : GA G, Ptheta ϕ * leftReg p * (Ptheta ϕ)⁻¹ = rightReg (foldSeed ϕ p)) ∧
      ((∀ g : G, ϕ (ϕ g) = g) → ∀ a b : GA G,
        lpHZ a b (foldSeed ϕ a) (foldSeed ϕ b) =
          blockDiag 2 (Ptheta ϕ) * lpHX a b (foldSeed ϕ a) (foldSeed ϕ b) *
            blockDiag 5 (Ptheta ϕ) * Pi23) := by
  constructor
  · intro p
    rw [P2M_9f20bdd9.Ptheta_inv]
    ext g h
    rw [P2M_9f20bdd9.mul_PthetaT, P2M_9f20bdd9.Ptheta_mul]
    simp only [leftReg, rightReg, P2M_9f20bdd9.coeff_foldSeed]
    congr 1
    simp [map_mul, map_inv, mul_inv_rev]
  · intro hϕ a b
    have hs : ∀ g, ϕ.symm g = ϕ g := by
      intro g
      rw [MulEquiv.symm_apply_eq, hϕ]
    ext ⟨i, g⟩ ⟨j, h⟩
    change _ = ((blockDiag 2 (Ptheta ϕ) * lpHX a b (foldSeed ϕ a) (foldSeed ϕ b) *
      blockDiag 5 (Ptheta ϕ)) * Pi23 (G := G)) (i, g) (j, h)
    rw [P2M_9f20bdd9.mul_Pi23, P2M_9f20bdd9.mul_blockDiag, P2M_9f20bdd9.blockDiag_mul]
    fin_cases i <;> fin_cases j <;>
      simp [lpHX, lpHZ, fiveBlockHX, fiveBlockHZ, leftReg, rightReg,
        P2M_9f20bdd9.coeff_foldSeed, hs, hϕ, theta, mul_inv_rev, Equiv.swap_apply_of_ne_of_ne]
