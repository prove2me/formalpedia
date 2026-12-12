-- Prove2me | solution 1 for PerfCompQPS.eq_4_2
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-11T23:32:05.356766+00:00
-- url     : https://prove2.me/submissions/762bcb29-3b98-4ed3-8ce5-c4acee92e60b

import Definitions.hex_71.hex_6a.Def_PerfCompQPS_FixedCI

open Matrix NovyPQZK.Main
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace FlaggedFidelity

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem sqrt_eq_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    psdSqrt A = cfc Real.sqrt A := by
  rw [psdSqrt, dif_pos hA, hA.cfc_eq]
  rfl

private theorem sqrt_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r) :
    psdSqrt (r • A) = Real.sqrt r • psdSqrt A := by
  have hs : (r • A).IsHermitian := by
    change star (r • A) = r • A
    simp [star_smul, hA.isSelfAdjoint.star_eq]
  rw [sqrt_eq_cfc hs, sqrt_eq_cfc hA, ← cfc_comp_const_mul r Real.sqrt A,
    ← cfc_const_mul (Real.sqrt r) Real.sqrt A]
  simp only [Real.sqrt_mul hr]

private theorem fidelity_smul {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {r : ℝ} (hr : 0 ≤ r) :
    fidelity (r • A) (r • B) = r * fidelity A B := by
  have hs : (psdSqrt A).IsHermitian := by
    rw [sqrt_eq_cfc hA]
    exact (cfc_predicate Real.sqrt A : IsSelfAdjoint _).isHermitian
  have hinner : (psdSqrt A * B * psdSqrt A).IsHermitian := by
    simpa only [hs.eq] using Matrix.isHermitian_mul_mul_conjTranspose (psdSqrt A) hB
  have hscale : Real.sqrt r * (r * Real.sqrt r) = r * r := by
    rw [mul_left_comm, Real.mul_self_sqrt hr]
  unfold fidelity
  rw [sqrt_smul hA hr]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [mul_assoc] at hinner
  rw [hscale, sqrt_smul hinner (mul_nonneg hr hr), Real.sqrt_mul_self hr, Matrix.trace_smul]
  simp [Complex.real_smul, Complex.mul_re]

private theorem map_sqrt (φ : Matrix ι ι ℂ →⋆ₐ[ℝ] Matrix κ κ ℂ)
    (hφ : Continuous φ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    φ (psdSqrt A) = psdSqrt (φ A) := by
  have hImage : IsSelfAdjoint (φ A) := hA.isSelfAdjoint.map φ
  rw [sqrt_eq_cfc hA, sqrt_eq_cfc hImage.isHermitian]
  exact φ.map_cfc Real.sqrt A Real.continuous_sqrt.continuousOn hφ hA.isSelfAdjoint hImage

private theorem reindex_fidelity (e : ι ≃ κ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    fidelity (A.reindex e e) (B.reindex e e) = fidelity A B := by
  let φ : Matrix ι ι ℂ →⋆ₐ[ℝ] Matrix κ κ ℂ :=
    { (Matrix.reindexAlgEquiv ℝ ℂ e).toAlgHom with map_star' := fun _ => rfl }
  have hc : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have hs : (psdSqrt A).IsHermitian := by
    rw [sqrt_eq_cfc hA]
    exact (cfc_predicate Real.sqrt A : IsSelfAdjoint _).isHermitian
  have hi : (psdSqrt A * B * psdSqrt A).IsHermitian := by
    simpa only [hs.eq] using Matrix.isHermitian_mul_mul_conjTranspose (psdSqrt A) hB
  change fidelity (φ A) (φ B) = fidelity A B
  unfold fidelity
  rw [← map_sqrt φ hc hA, ← map_mul, ← map_mul, ← map_sqrt φ hc hi]
  apply congrArg Complex.re
  exact e.symm.sum_comp (fun i => psdSqrt (psdSqrt A * B * psdSqrt A) i i)

private noncomputable def blockMap (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] :
    (κ → Matrix ι ι ℂ) →⋆ₐ[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
  { Matrix.blockDiagonalRingHom ι κ ℂ with
    commutes' := fun r => by
      change Matrix.blockDiagonal (algebraMap ℝ _ r) = algebraMap ℝ _ r
      simp [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal_smul]
    map_star' := fun A => (Matrix.blockDiagonal_conjTranspose A).symm }

set_option backward.isDefEq.respectTransparency false in
private theorem block_sqrt (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).IsHermitian) :
    psdSqrt (Matrix.blockDiagonal A) = Matrix.blockDiagonal (fun k => psdSqrt (A k)) := by
  let _ : ContinuousFunctionalCalculus ℂ (κ → Matrix ι ι ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  let _ : ContinuousFunctionalCalculus ℝ (κ → Matrix ι ι ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let φ := blockMap ι κ
  have ha : IsSelfAdjoint A := funext fun k => (hA k).isSelfAdjoint
  have himage : IsSelfAdjoint (φ A) := ha.map φ
  change psdSqrt (φ A) = φ (fun k => psdSqrt (A k))
  rw [sqrt_eq_cfc himage.isHermitian, ← φ.map_cfc Real.sqrt A Real.continuous_sqrt.continuousOn
    φ.toLinearMap.continuous_of_finiteDimensional ha himage]
  rw [cfc_map_pi (S := ℝ) Real.sqrt A Real.continuous_sqrt.continuousOn ha
    (fun k => (hA k).isSelfAdjoint)]
  simp_rw [sqrt_eq_cfc (hA _)]

private theorem block_fidelity (A B : κ → Matrix ι ι ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hB : ∀ k, (B k).IsHermitian) :
    fidelity (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) =
      ∑ k, fidelity (A k) (B k) := by
  have hs (k : κ) : (psdSqrt (A k)).IsHermitian := by
    rw [sqrt_eq_cfc (hA k)]
    exact (cfc_predicate Real.sqrt (A k) : IsSelfAdjoint _).isHermitian
  have hsand (k : κ) : (psdSqrt (A k) * B k * psdSqrt (A k)).IsHermitian := by
    simpa only [(hs k).eq] using Matrix.isHermitian_mul_mul_conjTranspose (psdSqrt (A k)) (hB k)
  unfold fidelity
  rw [block_sqrt A hA, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul,
    block_sqrt _ hsand, Matrix.trace_blockDiagonal, Complex.re_sum]

private noncomputable def branch {W : Type} [DecidableEq W] (A : Matrix W W ℂ)
    (B : Matrix Bool Bool ℂ) (a b : ℝ) (f : Bool) : Matrix (Bool × W) (Bool × W) ℂ :=
  if f then Matrix.blockDiagonal (fun _ : W => b • B)
  else (Matrix.blockDiagonal (fun _ : Bool => a • A)).reindex
    (Equiv.prodComm W Bool) (Equiv.prodComm W Bool)

private def flagOrder (W : Type) : ((Bool × W) × Bool) ≃ ((Bool × Bool) × W) where
  toFun x := ((x.2, x.1.1), x.1.2)
  invFun x := ((x.1.2, x.2), x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private theorem hermitian_blocks {D : κ → Matrix ι ι ℂ} (h : ∀ k, (D k).IsHermitian) :
    (Matrix.blockDiagonal D).IsHermitian := by
  change (Matrix.blockDiagonal D)ᴴ = Matrix.blockDiagonal D
  rw [Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext fun k => (h k).eq)

private theorem hermitian_branch {A : Matrix ι ι ℂ} {B : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℝ) (f : Bool) :
    (branch A B a b f).IsHermitian := by
  cases f
  · exact (hermitian_blocks (fun _ : Bool => hA.smul (IsSelfAdjoint.all a))).reindex _
  · exact hermitian_blocks (fun _ : ι => hB.smul (IsSelfAdjoint.all b))

private theorem flagged_sum {A D : Matrix ι ι ℂ} {B E : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian) (hE : E.IsHermitian)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fidelity (Matrix.blockDiagonal (branch A B a b)) (Matrix.blockDiagonal (branch D E a b))
      = 2 * (a * fidelity A D) + Fintype.card ι * (b * fidelity B E) := by
  rw [block_fidelity _ _ (hermitian_branch hA hB a b) (hermitian_branch hD hE a b),
    Fintype.sum_bool]
  simp only [branch, Bool.false_eq_true, if_false, if_true]
  rw [reindex_fidelity _ (hermitian_blocks fun _ : Bool => hA.smul (IsSelfAdjoint.all a))
    (hermitian_blocks fun _ : Bool => hD.smul (IsSelfAdjoint.all a))]
  rw [block_fidelity _ _ (fun _ : ι => hB.smul (IsSelfAdjoint.all b))
    (fun _ : ι => hE.smul (IsSelfAdjoint.all b)),
    block_fidelity _ _ (fun _ : Bool => hA.smul (IsSelfAdjoint.all a))
    (fun _ : Bool => hD.smul (IsSelfAdjoint.all a))]
  simp [fidelity_smul hA hD ha, fidelity_smul hB hE hb, nsmul_eq_mul]
  ring

end FlaggedFidelity

open PerfCompQPS FlaggedFidelity

theorem solution {μ : Type} [Fintype μ] [DecidableEq μ] (w : ℕ)
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (_hE0 : E.PosSemidef) (_hE1 : (1 - E).PosSemidef)
    (ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ)
    (hρ : IsDensity ρ) :
    fidelity (nqq E ρ) (sigmaQQ w) =
      1 / 2 * fidelity (WildeQIT.partialTraceLeft ρ) (((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ)) +
      1 / 2 * fidelity (calibR E ρ) ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
  classical
  let W := Fin w → Bool
  let A : Matrix W W ℂ := WildeQIT.partialTraceLeft ρ
  let B := calibR E ρ
  let D := ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix W W ℂ)
  let T := (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)
  let a : ℝ := 1 / 4
  let b : ℝ := (2 ^ w : ℝ)⁻¹ / 2
  have hA : A.IsHermitian := by
    change (WildeQIT.partialTraceLeft ρ)ᴴ = WildeQIT.partialTraceLeft ρ
    ext i j
    simp only [Matrix.conjTranspose_apply, WildeQIT.partialTraceLeft, Matrix.of_apply, star_sum]
    exact Finset.sum_congr rfl fun k _ => congrFun (congrFun hρ.1.isHermitian.eq (k, i)) (k, j)
  have hB : B.IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext z
    cases z <;> simp [Pi.star_apply]
  have hD : D.IsHermitian := Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hT : T.IsHermitian := Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  let Y := Matrix.blockDiagonal (branch A B a b)
  let S := Matrix.blockDiagonal (branch D T a b)
  have hy : nqq E ρ = Y.reindex (flagOrder W) (flagOrder W) := by
    ext ⟨⟨f,z⟩,i⟩ ⟨⟨g,t⟩,j⟩
    cases f <;> cases g <;> by_cases hz : z = t <;> by_cases hi : i = j <;>
      simp [Y, branch, flagOrder, Matrix.reindex_apply, Matrix.blockDiagonal_apply,
        nqq, A, B, a, b, hz, hi, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring
  have hs : sigmaQQ w = S.reindex (flagOrder W) (flagOrder W) := by
    ext ⟨⟨f,z⟩,i⟩ ⟨⟨g,t⟩,j⟩
    cases f <;> cases g <;> by_cases hz : z = t <;> by_cases hi : i = j <;>
      simp [S, branch, flagOrder, Matrix.reindex_apply, Matrix.blockDiagonal_apply, sigmaQQ,
        D, T, a, b, hz, hi, Complex.real_smul, pow_add] <;> ring
  rw [hy, hs, reindex_fidelity _ (hermitian_blocks (hermitian_branch hA hB a b))
    (hermitian_blocks (hermitian_branch hD hT a b))]
  change fidelity (Matrix.blockDiagonal (branch A B a b)) (Matrix.blockDiagonal (branch D T a b))
    = 1 / 2 * fidelity A D + 1 / 2 * fidelity B T
  rw [flagged_sum hA hD hB hT (show 0 ≤ a by norm_num [a]) (show 0 ≤ b by dsimp [b]; positivity)]
  have hc : Fintype.card W = 2 ^ w := by simp [W]
  rw [hc]
  push_cast
  dsimp only [a, b]
  field_simp
  ring
