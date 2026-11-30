-- Prove2me | solution 1 for SameStatePairs.survivor_cannot_certify
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:04:57.235128+00:00
-- url     : https://prove2.me/submissions/252e34dc-c659-4d1b-93d8-1a673bb8ef1e

import Mathlib
import Definitions.hex_6e.hex_de.Def_SameStatePairs_Basic

open Matrix

namespace SameStatePairs

theorem _root_.solution {Z N₁ N₂ : Type*} [Fintype Z] [Fintype N₁] [Fintype N₂] {k : ℕ}
    (hk : 1 ≤ k) (p : Z → ℝ) (hp : ∀ z, 0 < p z) (hp1 : ∑ z, p z = 1)
    (q₁ : N₁ → ℝ) (hq₁ : ∀ ν, 0 < q₁ ν) (hq₁1 : ∑ ν, q₁ ν = 1)
    (q₂ : N₂ → ℝ) (hq₂ : ∀ ν, 0 < q₂ ν) (hq₂1 : ∑ ν, q₂ ν = 1) :
    (∀ (e₁ : Z → N₁ → Fin k → ℝ) (e₂ : Z → N₂ → Fin k → ℝ),
      sceneFraction p q₁ e₁ = 1 → sceneFraction p q₂ e₂ = 1 →
      survivorBound k (sceneFraction p q₁ e₁) (sceneFraction p q₂ e₂) = 0) ∧
    (2 * k + 1 ≤ Fintype.card Z →
      ∃ f g : Z → Fin k → ℝ, IsCentered p f ∧ IsWhitened p f ∧ IsCentered p g ∧ IsWhitened p g ∧
        sceneFraction p q₁ (fun z _ => f z) = 1 ∧ sceneFraction p q₂ (fun z _ => g z) = 1 ∧
        ∀ Q : Matrix.orthogonalGroup (Fin k) ℝ,
          pairedResidual p q₁ q₂ (fun z _ => f z) (fun z _ => g z) Q = 2 * k) := by
  classical
  have sqNorm_rot {k : ℕ} (Q : Matrix.orthogonalGroup (Fin k) ℝ) (b : Fin k → ℝ) :
      sqNorm (rot Q b) = sqNorm b := by
    have hQ : (Q : Matrix (Fin k) (Fin k) ℝ)ᵀ * (Q : Matrix (Fin k) (Fin k) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).1 Q.2
    have e : ∀ w : Fin k → ℝ, sqNorm w = w ⬝ᵥ w := fun w => by
      simp only [sqNorm, dotProduct, sq]
    rw [e, e, rot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]

  have sqNorm_sub_rot {k : ℕ} (Q : Matrix.orthogonalGroup (Fin k) ℝ) (a b : Fin k → ℝ) :
      sqNorm (a - rot Q b) = sqNorm a + sqNorm b -
        2 * ∑ i, ∑ j, (Q : Matrix (Fin k) (Fin k) ℝ) i j * (a i * b j) := by
    have e : sqNorm (a - rot Q b) =
        sqNorm a + sqNorm (rot Q b) - 2 * ∑ i, a i * rot Q b i := by
      simp only [sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, sqNorm_rot]
    congr 2
    simp only [rot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

  have res_expand {k : ℕ} (p : Z → ℝ) (f g : Z → Fin k → ℝ)
      (Q : Matrix.orthogonalGroup (Fin k) ℝ) :
      rotResidual p f g Q = ∑ z, p z * sqNorm (f z) + ∑ z, p z * sqNorm (g z) -
        2 * ∑ i, ∑ j, (Q : Matrix (Fin k) (Fin k) ℝ) i j * ∑ z, p z * f z i * g z j := by
    simp only [rotResidual, sqNorm_sub_rot, mul_sub, mul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    congr 1
    have h1 : ∀ z, p z * (2 * ∑ i, ∑ j, (Q : Matrix (Fin k) (Fin k) ℝ) i j * (f z i * g z j)) =
        2 * ∑ i, ∑ j, (Q : Matrix (Fin k) (Fin k) ℝ) i j * (p z * f z i * g z j) := by
      intro z
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]

  have whitened_sum {k : ℕ} (p : Z → ℝ) (f : Z → Fin k → ℝ)
      (hw : IsWhitened p f) : ∑ z, p z * sqNorm (f z) = k := by
    simp only [sqNorm, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i : Fin k, ∑ z, p z * f z i ^ 2 = 1 := by
      intro i
      have := hw i i
      simp only [if_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun z _ => by ring
    simp [this]


  have exists_orthonormal (p : Z → ℝ) (hp : ∀ z, 0 < p z)
      (m : ℕ) (hm : m + 1 ≤ Fintype.card Z) :
      ∃ e : Fin m → Z → ℝ, (∀ a, ∑ z, p z * e a z = 0) ∧
        ∀ a b, ∑ z, p z * e a z * e b z = if a = b then 1 else 0 := by
    classical
    let s : EuclideanSpace ℝ Z := WithLp.toLp 2 (fun z => Real.sqrt (p z))
    have hZ : Nonempty Z := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨z₀⟩ := hZ
    have hs : s ≠ 0 := by
      intro h
      have := congrArg (fun x : EuclideanSpace ℝ Z => x z₀) h
      simp only [s] at this
      have h2 : Real.sqrt (p z₀) = 0 := by simpa using this
      exact (Real.sqrt_pos.2 (hp z₀)).ne' h2
    have hW : Module.finrank ℝ (Submodule.span ℝ {s})ᗮ + 1 = Fintype.card Z := by
      have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {s})
      rw [finrank_span_singleton hs, finrank_euclideanSpace] at this
      omega
    let b := stdOrthonormalBasis ℝ (Submodule.span ℝ {s})ᗮ
    let idx : Fin m → Fin (Module.finrank ℝ (Submodule.span ℝ {s})ᗮ) := fun a => ⟨a, by omega⟩
    have hidx : Function.Injective idx := fun a a' h => by
      simp only [idx, Fin.mk.injEq] at h; exact Fin.ext h
    let v : Fin m → EuclideanSpace ℝ Z := fun a => (b (idx a) : EuclideanSpace ℝ Z)
    have hinner : ∀ x y : EuclideanSpace ℝ Z, inner ℝ x y = ∑ z, x z * y z := by
      intro x y
      simp only [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun z _ => by simp [mul_comm]
    have horth : ∀ a, ∑ z, Real.sqrt (p z) * v a z = 0 := by
      intro a
      have hmem : (v a) ∈ (Submodule.span ℝ {s})ᗮ := (b (idx a)).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hinner] at hmem
      simpa [s] using hmem
    have hon : ∀ a a', ∑ z, v a z * v a' z = if a = a' then 1 else 0 := by
      intro a a'
      rw [← hinner]
      simp only [v]
      rw [← Submodule.coe_inner, b.inner_eq_ite]
      simp only [hidx.eq_iff]
    refine ⟨fun a z => v a z / Real.sqrt (p z), fun a => ?_, fun a a' => ?_⟩
    · rw [← horth a]
      refine Finset.sum_congr rfl fun z _ => ?_
      have key : ∀ c x : ℝ, c ≠ 0 → c ^ 2 * (x / c) = c * x := by
        intro c x hc; field_simp
      have := key (Real.sqrt (p z)) (v a z) (Real.sqrt_pos.2 (hp z)).ne'
      rwa [Real.sq_sqrt (hp z).le] at this
    · rw [← hon a a']
      refine Finset.sum_congr rfl fun z _ => ?_
      have key : ∀ c x y : ℝ, c ≠ 0 → c ^ 2 * (x / c) * (y / c) = x * y := by
        intro c x y hc; field_simp
      have := key (Real.sqrt (p z)) (v a z) (v a' z) (Real.sqrt_pos.2 (hp z)).ne'
      rwa [Real.sq_sqrt (hp z).le] at this
  constructor
  · intro e₁ e₂ h₁ h₂
    simp [survivorBound, h₁, h₂]
  intro hd
  obtain ⟨e, hec, hew⟩ := exists_orthonormal p hp (k + k) (by omega)
  let f : Z → Fin k → ℝ := fun z i => e (Fin.castAdd k i) z
  let g : Z → Fin k → ℝ := fun z i => e (Fin.natAdd k i) z
  have hfc : IsCentered p f := fun i => hec _
  have hgc : IsCentered p g := fun i => hec _
  have hfw : IsWhitened p f := fun i j => by
    simp only [f, hew, (Fin.castAdd_injective k k).eq_iff]
  have hgw : IsWhitened p g := fun i j => by
    simp only [g, hew, (Fin.natAdd_injective k k).eq_iff]
  have hfg : ∀ i j, ∑ z, p z * f z i * g z j = 0 := fun i j => by
    simp only [f, g, hew]
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have frac₁ (q : N₁ → ℝ) (hq : ∑ n, q n = 1)
      (u : Z → Fin k → ℝ) (hc : IsCentered p u) (hw : IsWhitened p u) :
      sceneFraction p q (fun z _ => u z) = 1 := by
    have cm (z : Z) (i : Fin k) : condMean q (fun z _ => u z) z i = u z i := by
      simp [condMean, ← Finset.sum_mul, hq]
    have cov : sceneCov p q (fun z _ => u z) = 1 := by
      ext i j
      simp only [sceneCov, cm, hc i, hc j, sub_zero, hw i j, Matrix.one_apply]
    have kr : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have roots : (Polynomial.X - 1 : Polynomial ℝ).roots = {1} := by
      simpa using Polynomial.roots_X_sub_C (1 : ℝ)
    simp [sceneFraction, cov, Matrix.charpoly_one, Polynomial.roots_pow, roots,
      Multiset.nsmul_singleton, kr]
  have frac₂ (q : N₂ → ℝ) (hq : ∑ n, q n = 1)
      (u : Z → Fin k → ℝ) (hc : IsCentered p u) (hw : IsWhitened p u) :
      sceneFraction p q (fun z _ => u z) = 1 := by
    have cm (z : Z) (i : Fin k) : condMean q (fun z _ => u z) z i = u z i := by
      simp [condMean, ← Finset.sum_mul, hq]
    have cov : sceneCov p q (fun z _ => u z) = 1 := by
      ext i j
      simp only [sceneCov, cm, hc i, hc j, sub_zero, hw i j, Matrix.one_apply]
    have kr : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have roots : (Polynomial.X - 1 : Polynomial ℝ).roots = {1} := by
      simpa using Polynomial.roots_X_sub_C (1 : ℝ)
    simp [sceneFraction, cov, Matrix.charpoly_one, Polynomial.roots_pow, roots,
      Multiset.nsmul_singleton, kr]
  refine ⟨f, g, hfc, hfw, hgc, hgw, frac₁ q₁ hq₁1 f hfc hfw, frac₂ q₂ hq₂1 g hgc hgw, fun Q => ?_⟩
  have red : pairedResidual p q₁ q₂ (fun z _ => f z) (fun z _ => g z) Q = rotResidual p f g Q := by
    unfold pairedResidual rotResidual
    apply Finset.sum_congr rfl
    intro z _
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hq₂1, hq₁1, mul_one]
  rw [red, res_expand, whitened_sum p f hfw, whitened_sum p g hgw]
  simp only [hfg, mul_zero, Finset.sum_const_zero]
  ring

end SameStatePairs
