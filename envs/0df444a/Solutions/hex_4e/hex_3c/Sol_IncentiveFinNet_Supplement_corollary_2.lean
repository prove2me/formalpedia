-- Prove2me | solution 1 for IncentiveFinNet.Supplement.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:12:41.698931+00:00
-- url     : https://prove2.me/submissions/056bc8bb-23b7-4793-95e2-d30ee8277f3e

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_e8.hex_e1.Def_IncentiveFinNet_Supplement_matK
import Definitions.hex_ae.hex_86.Def_IncentiveFinNet_Supplement_sharedSetting

open Matrix

open IncentiveFinNet
open IncentiveFinNet.Supplement

/-- **Corollary 2 (Shared `Σ`, all edges allowed)**, Jalan, Chakrabarti, Sarkar,
arXiv:2212.06808v3, A.4, pp.35–36 (cited as "Corollary A.4" in A.12–A.16): "Suppose `Σ_i = Σ` and
`Ψ_i = I_n` for all `i ∈ [n]`. Let `(λ_i, v_i)` denote the `i`th eigenvalue and eigenvector of
`Γ^{−1/2}ΣΓ^{−1/2}`. Then, the network `W` can be written in two equivalent ways:
`vec(W) = ½(Γ ⊗ Σ + Σ ⊗ Γ)⁻¹ vec(M + Mᵀ)`,
`W = Γ^{−1/2}(Σ_{i,j} [v_iᵀΓ^{−1/2}(M + Mᵀ)Γ^{−1/2}v_j / (2(λ_i + λ_j))] v_i v_jᵀ)Γ^{−1/2}`.
The prices can be written as:
`vec(P) = (Γ⁻¹ ⊗ Σ⁻¹ + Σ⁻¹ ⊗ Γ⁻¹)⁻¹ vec(Σ⁻¹MΓ⁻¹ − Γ⁻¹MᵀΣ⁻¹)`,
`P = Γ^{1/2}(Σ_{i,j} [v_iᵀΓ^{1/2}(Σ⁻¹MΓ⁻¹ − Γ⁻¹MᵀΣ⁻¹)Γ^{1/2}v_j / (λ_i⁻¹ + λ_j⁻¹)] v_i v_jᵀ)Γ^{1/2}`."

Stated for every `M`, every `Σ ≻ 0`, every `γ > 0` and every orthonormal eigenbasis `(λ_i, v_i)`
of `Γ^{−1/2}ΣΓ^{−1/2}`: a stable point exists, and every stable point `(W, P)` of the setting
`(µ_i, Σ, γ_i)` satisfies all four identities.

**Formalization Note**
* The setting is `sharedSetting M Σ γ` (`Σ_i = Σ`, `J_i = [n]`).
* "The `i`th eigenvalue and eigenvector" is read as an orthonormal eigenbasis
  (`v_i ⬝ v_j = δ_ij`, `Γ^{−1/2}ΣΓ^{−1/2} v_i = λ_i v_i`), as used in the proof (p.36,
  `(K′)⁻¹ = Σ_{i,j} (λ_i + λ_j)⁻¹ (v_i ⊗ v_j)(v_i ⊗ v_j)ᵀ`); for eigenvectors that are not unit
  vectors the second and fourth formulas fail.
* `vec` is `vecPair` (column stacking), `⊗` is `Matrix.kroneckerMap (· * ·)` (p.7), `⁻¹` is
  `Matrix.inv` (the matrices are invertible), `v_iᵀ X v_j` is `v i ⬝ᵥ (X *ᵥ v j)` and `v_i v_jᵀ` is
  `vecMulVec (v i) (v j)`.
* The existence clause is not printed in the corollary; it is what "the network `W`" presupposes
  (Theorem 1 and the proof's invertibility argument). -/
theorem solution {n : ℕ} (M Sig : Matrix (Fin n) (Fin n) ℝ) (γ : Fin n → ℝ)
    (hγ : ∀ i, 0 < γ i) (hSig : Sig.PosDef) (lam : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (hv_orth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hv_eig : ∀ i, (GamInvSqrt γ * Sig * GamInvSqrt γ) *ᵥ v i = lam i • v i) :
    (∃ W P : Matrix (Fin n) (Fin n) ℝ, Stable (sharedSetting M Sig γ hγ hSig) W P) ∧
    ∀ W P : Matrix (Fin n) (Fin n) ℝ, Stable (sharedSetting M Sig γ hγ hSig) W P →
      vecPair W = ((1 / 2 : ℝ) • (Matrix.kroneckerMap (· * ·) (Gam γ) Sig +
          Matrix.kroneckerMap (· * ·) Sig (Gam γ))⁻¹) *ᵥ vecPair (M + Mᵀ) ∧
      W = GamInvSqrt γ * (∑ i, ∑ j,
          ((v i ⬝ᵥ ((GamInvSqrt γ * (M + Mᵀ) * GamInvSqrt γ) *ᵥ v j)) / (2 * (lam i + lam j))) •
            vecMulVec (v i) (v j)) * GamInvSqrt γ ∧
      vecPair P = (Matrix.kroneckerMap (· * ·) (Gam γ)⁻¹ Sig⁻¹ +
          Matrix.kroneckerMap (· * ·) Sig⁻¹ (Gam γ)⁻¹)⁻¹ *ᵥ
            vecPair (Sig⁻¹ * M * (Gam γ)⁻¹ - (Gam γ)⁻¹ * Mᵀ * Sig⁻¹) ∧
      P = GamSqrt γ * (∑ i, ∑ j,
          ((v i ⬝ᵥ ((GamSqrt γ * (Sig⁻¹ * M * (Gam γ)⁻¹ - (Gam γ)⁻¹ * Mᵀ * Sig⁻¹) * GamSqrt γ) *ᵥ
              v j)) / ((lam i)⁻¹ + (lam j)⁻¹)) • vecMulVec (v i) (v j)) * GamSqrt γ := by
                classical
                have hsq : ∀ i, Real.sqrt (γ i) * Real.sqrt (γ i) = γ i := fun i => Real.mul_self_sqrt (hγ i).le
                have hsqpos : ∀ i, 0 < Real.sqrt (γ i) := fun i => Real.sqrt_pos.mpr (hγ i)
                have hGinv : (Gam γ)⁻¹ = diagonal (fun i => (γ i)⁻¹) := by
                  apply Matrix.inv_eq_right_inv
                  rw [Gam, diagonal_mul_diagonal, ← diagonal_one]
                  congr 1; funext i; exact mul_inv_cancel₀ (hγ i).ne'
                have hGiGs : GamInvSqrt γ * GamSqrt γ = 1 := by
                  rw [GamInvSqrt, GamSqrt, diagonal_mul_diagonal, ← diagonal_one]
                  congr 1; funext i; exact inv_mul_cancel₀ (hsqpos i).ne'
                have hGsGi : GamSqrt γ * GamInvSqrt γ = 1 := by
                  rw [GamInvSqrt, GamSqrt, diagonal_mul_diagonal, ← diagonal_one]
                  congr 1; funext i; exact mul_inv_cancel₀ (hsqpos i).ne'
                have hGGi : Gam γ * GamInvSqrt γ = GamSqrt γ := by
                  rw [GamInvSqrt, GamSqrt, Gam, diagonal_mul_diagonal]
                  congr 1; funext i; have := (hsqpos i).ne'; have := (hγ i).ne'; field_simp; nlinarith [hsq i, hsqpos i]
                have hGiG : GamInvSqrt γ * Gam γ = GamSqrt γ := by
                  rw [GamInvSqrt, GamSqrt, Gam, diagonal_mul_diagonal]
                  congr 1; funext i; have := (hsqpos i).ne'; have := (hγ i).ne'; field_simp; nlinarith [hsq i, hsqpos i]
                have hGinvGs : (Gam γ)⁻¹ * GamSqrt γ = GamInvSqrt γ := by
                  rw [hGinv, GamInvSqrt, GamSqrt, diagonal_mul_diagonal]
                  congr 1; funext i; have := (hsqpos i).ne'; have := (hγ i).ne'; field_simp; nlinarith [hsq i, hsqpos i]
                have hGsGinv : GamSqrt γ * (Gam γ)⁻¹ = GamInvSqrt γ := by
                  rw [hGinv, GamInvSqrt, GamSqrt, diagonal_mul_diagonal]
                  congr 1; funext i; have := (hsqpos i).ne'; have := (hγ i).ne'; field_simp; nlinarith [hsq i, hsqpos i]
                have hGGinv : Gam γ * (Gam γ)⁻¹ = 1 := by
                  rw [hGinv, Gam, diagonal_mul_diagonal, ← diagonal_one]
                  congr 1; funext i; exact mul_inv_cancel₀ (hγ i).ne'
                have hGinvG : (Gam γ)⁻¹ * Gam γ = 1 := by
                  rw [hGinv, Gam, diagonal_mul_diagonal, ← diagonal_one]
                  congr 1; funext i; exact inv_mul_cancel₀ (hγ i).ne'
                have hGt : (Gam γ)ᵀ = Gam γ := diagonal_transpose _
                have hGst : (GamSqrt γ)ᵀ = GamSqrt γ := diagonal_transpose _
                have hGit : (GamInvSqrt γ)ᵀ = GamInvSqrt γ := diagonal_transpose _
                have hGinvt : ((Gam γ)⁻¹)ᵀ = (Gam γ)⁻¹ := by rw [hGinv]; exact diagonal_transpose _
                have hSigT : Sigᵀ = Sig := by
                  have := hSig.isHermitian.eq
                  simpa [conjTranspose_eq_transpose_of_trivial] using this
                have hSigU : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig.isUnit
                have hSS : Sig * Sig⁻¹ = 1 := mul_nonsing_inv _ hSigU
                have hSiS : Sig⁻¹ * Sig = 1 := nonsing_inv_mul _ hSigU
                have hSigInvT : (Sig⁻¹)ᵀ = Sig⁻¹ := by rw [transpose_nonsing_inv, hSigT]
                have hSsym : ∀ x y : Fin n → ℝ, x ⬝ᵥ (Sig *ᵥ y) = y ⬝ᵥ (Sig *ᵥ x) := by
                  intro x y
                  rw [dotProduct_mulVec, ← mulVec_transpose, hSigT, dotProduct_comm]
                -- orthonormal basis facts
                have hVV : ∀ a c : Fin n, ∑ i, v i a * v i c = if a = c then 1 else 0 := by
                  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i => v i a
                  have h1 : Vᵀ * V = 1 := by
                    ext i j
                    simp only [V, mul_apply, transpose_apply, of_apply, one_apply]
                    rw [← hv_orth i j]; rfl
                  have h2 : V * Vᵀ = 1 := mul_eq_one_comm.mp h1
                  intro a c
                  have := congrFun (congrFun h2 a) c
                  simpa [V, mul_apply, one_apply] using this
                have hexp1 : ∀ (u : Fin n → ℝ) b, ∑ j, (u ⬝ᵥ v j) * v j b = u b := by
                  intro u b
                  simp only [dotProduct, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  simp_rw [mul_assoc, ← Finset.mul_sum, hVV]
                  simp
                have hexp : ∀ Y : Matrix (Fin n) (Fin n) ℝ,
                    Y = ∑ i, ∑ j, (v i ⬝ᵥ (Y *ᵥ v j)) • vecMulVec (v i) (v j) := by
                  intro Y; ext a b
                  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
                  have h1 : ∀ i, ∑ j, (v i ⬝ᵥ (Y *ᵥ v j)) * (v i a * v j b) = v i a * (v i ᵥ* Y) b := by
                    intro i
                    rw [← hexp1 (v i ᵥ* Y) b, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [dotProduct_mulVec]; ring
                  simp_rw [h1]
                  have h2 : ∀ i, (v i ᵥ* Y) b = (fun c => Y c b) ⬝ᵥ v i := by
                    intro i; rw [dotProduct_comm]; rfl
                  simp_rw [h2, mul_comm (v _ a)]
                  exact (hexp1 (fun c => Y c b) a).symm
                have hsyl : ∀ (T Y C : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ), Tᵀ = T →
                    (∀ i, T *ᵥ v i = μ i • v i) → T * Y + Y * T = C →
                    ∀ i j, (v i ⬝ᵥ (Y *ᵥ v j)) * (μ i + μ j) = v i ⬝ᵥ (C *ᵥ v j) := by
                  intro T Y C μ hT hTv hC i j
                  rw [← hC, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hTv j, dotProduct_add,
                    dotProduct_mulVec (v i) T, ← mulVec_transpose, hT, hTv i, mulVec_smul, smul_dotProduct,
                    dotProduct_smul, smul_eq_mul, smul_eq_mul]
                  ring
                have hlam : ∀ i, 0 < lam i := by
                  intro i
                  have hvi : v i ≠ 0 := by
                    intro h; have := hv_orth i i; simp [h] at this
                  have hx : GamInvSqrt γ *ᵥ v i ≠ 0 := by
                    intro h; apply hvi
                    have := congrArg (GamSqrt γ *ᵥ ·) h
                    simpa [mulVec_mulVec, hGsGi] using this
                  have hpos := hSig.dotProduct_mulVec_pos hx
                  have : lam i = v i ⬝ᵥ ((GamInvSqrt γ * Sig * GamInvSqrt γ) *ᵥ v i) := by
                    rw [hv_eig, dotProduct_smul, hv_orth]; simp
                  rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hGit]
                  simpa using hpos
                have hvec : ∀ A B X : Matrix (Fin n) (Fin n) ℝ,
                    Matrix.kroneckerMap (· * ·) B A *ᵥ vecPair X = vecPair (A * X * Bᵀ) := by
                  intro A B X; funext p
                  simp only [mulVec, dotProduct, vecPair, kroneckerMap_apply, mul_apply, transpose_apply,
                    Fintype.sum_prod_type, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
                have hvecinj : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, vecPair X = vecPair Y → X = Y := by
                  intro X Y h; ext a b; exact congrFun h (b, a)
                have hGpd : (Gam γ).PosDef := PosDef.diagonal hγ
                have hGinvpd : ((Gam γ)⁻¹).PosDef := hGpd.inv
                have hKu : IsUnit (Matrix.kroneckerMap (· * ·) (Gam γ) Sig +
                    Matrix.kroneckerMap (· * ·) Sig (Gam γ)).det :=
                  (Matrix.isUnit_iff_isUnit_det _).mp ((hGpd.kronecker hSig).add (hSig.kronecker hGpd)).isUnit
                have hK2u : IsUnit (Matrix.kroneckerMap (· * ·) (Gam γ)⁻¹ Sig⁻¹ +
                    Matrix.kroneckerMap (· * ·) Sig⁻¹ (Gam γ)⁻¹).det :=
                  (Matrix.isUnit_iff_isUnit_det _).mp
                    ((hGinvpd.kronecker hSig.inv).add (hSig.inv.kronecker hGinvpd)).isUnit
                have hutil : ∀ (i : Fin n) (W' P' : Matrix (Fin n) (Fin n) ℝ),
                    (sharedSetting M Sig γ hγ hSig).utility i W' P' =
                      (fun j => W' j i) ⬝ᵥ (fun j => M j i - P' j i) -
                        γ i * ((fun j => W' j i) ⬝ᵥ (Sig *ᵥ fun j => W' j i)) := by
                  intro i W' P'; rfl
                have hfoc : ∀ W P, Stable (sharedSetting M Sig γ hγ hSig) W P →
                    M - P = (2:ℝ) • (Sig * W * Gam γ) := by
                  intro W P hst
                  obtain ⟨⟨hW, hP, -⟩, hmax⟩ := hst
                  have key : ∀ i, (fun j => M j i - P j i) = (2 * γ i) • (Sig *ᵥ fun j => W j i) := by
                    intro i
                    set w : Fin n → ℝ := fun j => W j i with hw
                    set b : Fin n → ℝ := fun j => M j i - P j i with hb
                    have hle : ∀ x : Fin n → ℝ, x ⬝ᵥ b - γ i * (x ⬝ᵥ (Sig *ᵥ x)) ≤
                        w ⬝ᵥ b - γ i * (w ⬝ᵥ (Sig *ᵥ w)) := by
                      intro x
                      let W' : Matrix (Fin n) (Fin n) ℝ :=
                        Matrix.of fun a c => if c = i then x a else if a = i then x c else 0
                      have hW'f : Feasible (sharedSetting M Sig γ hγ hSig) W' P := by
                        refine ⟨?_, hP, ?_⟩
                        · ext a c; simp only [W', transpose_apply, of_apply]
                          by_cases h1 : a = i <;> by_cases h2 : c = i <;> simp [h1, h2]
                        · intro a k hk; simp [sharedSetting] at hk
                      have := hmax i W' hW'f
                      rw [hutil, hutil] at this
                      have hx : (fun j => W' j i) = x := by funext j; simp [W']
                      rw [hx] at this
                      exact this
                    set g := b - (2 * γ i) • (Sig *ᵥ w) with hg
                    have hgg : g ⬝ᵥ g = g ⬝ᵥ b - 2 * γ i * (g ⬝ᵥ (Sig *ᵥ w)) := by
                      conv_lhs => rw [hg]
                      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
                    have hc : 0 ≤ g ⬝ᵥ (Sig *ᵥ g) := by
                      simpa using hSig.posSemidef.dotProduct_mulVec_nonneg g
                    have hquad : ∀ t : ℝ, t * (g ⬝ᵥ g) - γ i * (g ⬝ᵥ (Sig *ᵥ g)) * t ^ 2 ≤ 0 := by
                      intro t
                      have h := hle (w + t • g)
                      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
                        dotProduct_smul, smul_eq_mul] at h
                      have hs := hSsym w g
                      rw [hgg]
                      rw [hs] at h
                      nlinarith [h]
                    set a := g ⬝ᵥ g
                    set c := γ i * (g ⬝ᵥ (Sig *ᵥ g))
                    have hc0 : 0 ≤ c := mul_nonneg (hγ i).le hc
                    have ha0 : 0 ≤ a := by
                      show 0 ≤ g ⬝ᵥ g
                      simp only [dotProduct]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
                    have h1 := hquad (a / (c + 1))
                    have e : a / (c + 1) * a - c * (a / (c + 1)) ^ 2 = (a / (c + 1)) ^ 2 := by
                      field_simp; ring
                    rw [e] at h1
                    have h2 : a / (c + 1) = 0 := by nlinarith [sq_nonneg (a / (c + 1))]
                    have h3 : a = 0 := by
                      rcases div_eq_zero_iff.mp h2 with h | h
                      · exact h
                      · linarith
                    have h4 : g = 0 := dotProduct_self_eq_zero.mp h3
                    have h5 := sub_eq_zero.mp h4
                    exact h5
                  ext j i
                  have := congrFun (key i) j
                  simp only [Pi.smul_apply, smul_eq_mul] at this
                  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Gam, mul_diagonal]
                  rw [this]
                  simp only [mulVec, dotProduct, mul_apply]
                  ring
                have hstab : ∀ W P, Wᵀ = W → Pᵀ = -P → M - P = (2:ℝ) • (Sig * W * Gam γ) →
                    Stable (sharedSetting M Sig γ hγ hSig) W P := by
                  intro W P hW hP hF
                  refine ⟨⟨hW, hP, fun i k hk => by simp [sharedSetting] at hk⟩, ?_⟩
                  intro i W' _
                  rw [hutil, hutil]
                  have key : (fun j => M j i - P j i) = (2 * γ i) • (Sig *ᵥ fun j => W j i) := by
                    funext j
                    have := congrFun (congrFun hF j) i
                    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Gam, mul_diagonal] at this
                    rw [this]
                    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_apply]
                    ring
                  rw [key]
                  set x : Fin n → ℝ := fun j => W' j i
                  set w : Fin n → ℝ := fun j => W j i
                  have hpsd : 0 ≤ (x - w) ⬝ᵥ (Sig *ᵥ (x - w)) := by
                    simpa using hSig.posSemidef.dotProduct_mulVec_nonneg (x - w)
                  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub] at hpsd
                  simp only [dotProduct_smul, smul_eq_mul]
                  have hs := hSsym x w
                  rw [← hs] at hpsd
                  nlinarith [mul_nonneg (hγ i).le hpsd]
                have hvadd : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, vecPair X + vecPair Y = vecPair (X + Y) :=
                  fun _ _ => rfl
                have hvsmul : ∀ (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ), c • vecPair X = vecPair (c • X) :=
                  fun _ _ => rfl
                have cGiGs : ∀ X : Matrix (Fin n) (Fin n) ℝ, GamInvSqrt γ * (GamSqrt γ * X) = X := by
                  intro X; rw [← Matrix.mul_assoc, hGiGs, Matrix.one_mul]
                have cGsGi : ∀ X : Matrix (Fin n) (Fin n) ℝ, GamSqrt γ * (GamInvSqrt γ * X) = X := by
                  intro X; rw [← Matrix.mul_assoc, hGsGi, Matrix.one_mul]
                have cGiG : ∀ X : Matrix (Fin n) (Fin n) ℝ, GamInvSqrt γ * (Gam γ * X) = GamSqrt γ * X := by
                  intro X; rw [← Matrix.mul_assoc, hGiG]
                have cGGi : ∀ X : Matrix (Fin n) (Fin n) ℝ, Gam γ * (GamInvSqrt γ * X) = GamSqrt γ * X := by
                  intro X; rw [← Matrix.mul_assoc, hGGi]
                have cGinvGs : ∀ X : Matrix (Fin n) (Fin n) ℝ, (Gam γ)⁻¹ * (GamSqrt γ * X) = GamInvSqrt γ * X := by
                  intro X; rw [← Matrix.mul_assoc, hGinvGs]
                have cGsGinv : ∀ X : Matrix (Fin n) (Fin n) ℝ, GamSqrt γ * ((Gam γ)⁻¹ * X) = GamInvSqrt γ * X := by
                  intro X; rw [← Matrix.mul_assoc, hGsGinv]
                have cGGinv : ∀ X : Matrix (Fin n) (Fin n) ℝ, Gam γ * ((Gam γ)⁻¹ * X) = X := by
                  intro X; rw [← Matrix.mul_assoc, hGGinv, Matrix.one_mul]
                have cGinvG : ∀ X : Matrix (Fin n) (Fin n) ℝ, (Gam γ)⁻¹ * (Gam γ * X) = X := by
                  intro X; rw [← Matrix.mul_assoc, hGinvG, Matrix.one_mul]
                have cSS : ∀ X : Matrix (Fin n) (Fin n) ℝ, Sig * (Sig⁻¹ * X) = X := by
                  intro X; rw [← Matrix.mul_assoc, hSS, Matrix.one_mul]
                have cSiS : ∀ X : Matrix (Fin n) (Fin n) ℝ, Sig⁻¹ * (Sig * X) = X := by
                  intro X; rw [← Matrix.mul_assoc, hSiS, Matrix.one_mul]
                have hSt : (GamInvSqrt γ * Sig * GamInvSqrt γ)ᵀ = GamInvSqrt γ * Sig * GamInvSqrt γ := by
                  rw [transpose_mul, transpose_mul, hGit, hSigT, Matrix.mul_assoc]
                have hTt : (GamSqrt γ * Sig⁻¹ * GamSqrt γ)ᵀ = GamSqrt γ * Sig⁻¹ * GamSqrt γ := by
                  rw [transpose_mul, transpose_mul, hGst, hSigInvT, Matrix.mul_assoc]
                have hTv : ∀ i, (GamSqrt γ * Sig⁻¹ * GamSqrt γ) *ᵥ v i = (lam i)⁻¹ • v i := by
                  intro i
                  have hTS : (GamSqrt γ * Sig⁻¹ * GamSqrt γ) * (GamInvSqrt γ * Sig * GamInvSqrt γ) = 1 := by
                    simp only [Matrix.mul_assoc, cGsGi, cSiS, hGsGi]
                  have h1 : ((GamSqrt γ * Sig⁻¹ * GamSqrt γ) * (GamInvSqrt γ * Sig * GamInvSqrt γ)) *ᵥ v i =
                      (GamSqrt γ * Sig⁻¹ * GamSqrt γ) *ᵥ (lam i • v i) := by
                    rw [← mulVec_mulVec, hv_eig]
                  rw [hTS, one_mulVec, mulVec_smul] at h1
                  conv_rhs => rw [h1]
                  rw [smul_smul, inv_mul_cancel₀ (hlam i).ne', one_smul]
                refine ⟨?_, fun W P hst => ?_⟩
                · -- existence
                  set K := Matrix.kroneckerMap (· * ·) (Gam γ) Sig + Matrix.kroneckerMap (· * ·) Sig (Gam γ)
                    with hKdef
                  let x₀ := K⁻¹ *ᵥ ((1 / 2 : ℝ) • vecPair (M + Mᵀ))
                  let W₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => x₀ (b, a)
                  have hW₁ : vecPair W₁ = x₀ := rfl
                  have hKx : K *ᵥ vecPair W₁ = vecPair ((1 / 2 : ℝ) • (M + Mᵀ)) := by
                    rw [hW₁, mulVec_mulVec, mul_nonsing_inv _ hKu, one_mulVec]; rfl
                  have hE1 : Sig * W₁ * Gam γ + Gam γ * W₁ * Sig = (1 / 2 : ℝ) • (M + Mᵀ) := by
                    apply hvecinj
                    rw [← hKx, hKdef, add_mulVec, hvec, hvec, hGt, hSigT, hvadd]
                  have hE2 : Sig * W₁ᵀ * Gam γ + Gam γ * W₁ᵀ * Sig = (1 / 2 : ℝ) • (M + Mᵀ) := by
                    have := congrArg Matrix.transpose hE1
                    simp only [transpose_add, transpose_mul, transpose_smul, transpose_transpose, hGt,
                      hSigT] at this
                    rw [add_comm (Mᵀ) M] at this
                    rw [← this, add_comm, Matrix.mul_assoc, Matrix.mul_assoc]
                  set W₀ := (1 / 2 : ℝ) • (W₁ + W₁ᵀ) with hW₀def
                  have hE0 : Sig * W₀ * Gam γ + Gam γ * W₀ * Sig = (1 / 2 : ℝ) • (M + Mᵀ) := by
                    calc Sig * W₀ * Gam γ + Gam γ * W₀ * Sig
                        = (1 / 2 : ℝ) • ((Sig * W₁ * Gam γ + Gam γ * W₁ * Sig) +
                            (Sig * W₁ᵀ * Gam γ + Gam γ * W₁ᵀ * Sig)) := by
                          simp only [hW₀def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
                            smul_add]
                          abel
                      _ = (1 / 2 : ℝ) • (M + Mᵀ) := by
                          rw [hE1, hE2, ← two_smul ℝ, smul_smul]; norm_num
                  have hW₀t : W₀ᵀ = W₀ := by
                    rw [hW₀def, transpose_smul, transpose_add, transpose_transpose, add_comm]
                  have h2 : (2:ℝ) • (Sig * W₀ * Gam γ) + (2:ℝ) • (Gam γ * W₀ * Sig) = M + Mᵀ := by
                    rw [← smul_add, hE0, smul_smul]; norm_num
                  refine ⟨W₀, M - (2:ℝ) • (Sig * W₀ * Gam γ), hstab _ _ hW₀t ?_ ?_⟩
                  · rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hW₀t, hGt, hSigT,
                      ← Matrix.mul_assoc]
                    have : Mᵀ = (2:ℝ) • (Sig * W₀ * Gam γ) + (2:ℝ) • (Gam γ * W₀ * Sig) - M := by
                      rw [h2]; abel
                    rw [this]; abel
                  · rw [sub_sub_cancel]
                · have hF := hfoc W P hst
                  obtain ⟨⟨hW, hP, -⟩, -⟩ := hst
                  have hF' : Mᵀ + P = (2:ℝ) • (Gam γ * W * Sig) := by
                    have := congrArg Matrix.transpose hF
                    rw [transpose_sub, hP, transpose_smul, transpose_mul, transpose_mul, hW, hGt, hSigT,
                      sub_neg_eq_add] at this
                    rw [this, Matrix.mul_assoc]
                  have hSyl : Sig * W * Gam γ + Gam γ * W * Sig = (1 / 2 : ℝ) • (M + Mᵀ) := by
                    have : M + Mᵀ = (2:ℝ) • (Sig * W * Gam γ + Gam γ * W * Sig) := by
                      rw [smul_add, ← hF, ← hF']; abel
                    rw [this, smul_smul]; norm_num
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · have hKW : (Matrix.kroneckerMap (· * ·) (Gam γ) Sig +
                        Matrix.kroneckerMap (· * ·) Sig (Gam γ)) *ᵥ vecPair W = (1 / 2 : ℝ) • vecPair (M + Mᵀ) := by
                      rw [add_mulVec, hvec, hvec, hGt, hSigT, hvadd, hSyl]; rfl
                    rw [smul_mulVec, ← mulVec_smul, ← hKW, mulVec_mulVec, nonsing_inv_mul _ hKu,
                      one_mulVec]
                  · obtain ⟨Y, hY⟩ : ∃ Y, Y = GamSqrt γ * W * GamSqrt γ := ⟨_, rfl⟩
                    have hWY : W = GamInvSqrt γ * Y * GamInvSqrt γ := by
                      rw [hY]; simp only [Matrix.mul_assoc, cGiGs, hGsGi, Matrix.mul_one]
                    have hSY : (GamInvSqrt γ * Sig * GamInvSqrt γ) * Y + Y * (GamInvSqrt γ * Sig * GamInvSqrt γ)
                        = (1 / 2 : ℝ) • (GamInvSqrt γ * (M + Mᵀ) * GamInvSqrt γ) := by
                      have : (1 / 2 : ℝ) • (GamInvSqrt γ * (M + Mᵀ) * GamInvSqrt γ) =
                          GamInvSqrt γ * (Sig * W * Gam γ + Gam γ * W * Sig) * GamInvSqrt γ := by
                        rw [hSyl, Matrix.mul_smul, Matrix.smul_mul]
                      rw [this, hY]
                      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, cGiGs, cGsGi, cGiG, cGGi,
                        hGGi, hGiG, hGiGs, hGsGi, Matrix.mul_one]
                    have hc := hsyl _ Y _ lam hSt hv_eig hSY
                    conv_lhs => rw [hWY, hexp Y]
                    congr 2
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                    congr 1
                    have h := hc i j
                    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h
                    have hpos : 0 < lam i + lam j := add_pos (hlam i) (hlam j)
                    field_simp
                    linarith
                  · have hM1 : M = P + (2:ℝ) • (Sig * W * Gam γ) := by rw [← hF]; abel
                    have hM2 : Mᵀ = (2:ℝ) • (Gam γ * W * Sig) - P := by rw [← hF']; abel
                    have hB : Sig⁻¹ * P * (Gam γ)⁻¹ + (Gam γ)⁻¹ * P * Sig⁻¹ =
                        Sig⁻¹ * M * (Gam γ)⁻¹ - (Gam γ)⁻¹ * Mᵀ * Sig⁻¹ := by
                      rw [hM2, hM1]
                      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
                        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, cSiS, cGinvG, hGGinv, hSS,
                        Matrix.mul_one]
                      abel
                    have hK2P : (Matrix.kroneckerMap (· * ·) (Gam γ)⁻¹ Sig⁻¹ +
                        Matrix.kroneckerMap (· * ·) Sig⁻¹ (Gam γ)⁻¹) *ᵥ vecPair P =
                        vecPair (Sig⁻¹ * M * (Gam γ)⁻¹ - (Gam γ)⁻¹ * Mᵀ * Sig⁻¹) := by
                      rw [add_mulVec, hvec, hvec, hGinvt, hSigInvT, hvadd, hB]
                    rw [← hK2P, mulVec_mulVec, nonsing_inv_mul _ hK2u, one_mulVec]
                  · have hM1 : M = P + (2:ℝ) • (Sig * W * Gam γ) := by rw [← hF]; abel
                    have hM2 : Mᵀ = (2:ℝ) • (Gam γ * W * Sig) - P := by rw [← hF']; abel
                    have hB : Sig⁻¹ * P * (Gam γ)⁻¹ + (Gam γ)⁻¹ * P * Sig⁻¹ =
                        Sig⁻¹ * M * (Gam γ)⁻¹ - (Gam γ)⁻¹ * Mᵀ * Sig⁻¹ := by
                      rw [hM2, hM1]
                      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
                        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, cSiS, cGinvG, hGGinv, hSS,
                        Matrix.mul_one]
                      abel
                    obtain ⟨Z, hZ⟩ : ∃ Z, Z = GamInvSqrt γ * P * GamInvSqrt γ := ⟨_, rfl⟩
                    have hPZ : P = GamSqrt γ * Z * GamSqrt γ := by
                      rw [hZ]; simp only [Matrix.mul_assoc, cGsGi, hGiGs, Matrix.mul_one]
                    have hTZ : (GamSqrt γ * Sig⁻¹ * GamSqrt γ) * Z + Z * (GamSqrt γ * Sig⁻¹ * GamSqrt γ)
                        = GamSqrt γ * (Sig⁻¹ * M * (Gam γ)⁻¹ - (Gam γ)⁻¹ * Mᵀ * Sig⁻¹) * GamSqrt γ := by
                      rw [← hB, hZ]
                      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, cGiGs, cGsGi, cGinvGs,
                        cGsGinv, hGinvGs, hGsGinv, hGiGs, hGsGi, Matrix.mul_one]
                    have hc := hsyl _ Z _ (fun i => (lam i)⁻¹) hTt hTv hTZ
                    conv_lhs => rw [hPZ, hexp Z]
                    congr 2
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                    congr 1
                    have h := hc i j
                    have hpos : 0 < (lam i)⁻¹ + (lam j)⁻¹ :=
                      add_pos (inv_pos.mpr (hlam i)) (inv_pos.mpr (hlam j))
                    rw [eq_div_iff hpos.ne']
                    exact h
