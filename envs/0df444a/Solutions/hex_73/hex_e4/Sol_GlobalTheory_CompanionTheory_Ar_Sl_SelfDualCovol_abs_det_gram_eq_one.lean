-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.abs_det_gram_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:38.457436+00:00
-- url     : https://prove2.me/submissions/7ac5ff6a-0453-4859-b06a-3170daa12919

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
namespace GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
theorem _root_.solution {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (bR : Module.Basis ι ℝ V)
    (hdet : (Matrix.of fun i j => E (bR i) (bR j)).det ≠ 0)
    (hint : ∀ i j, ∃ k : ℤ, E (bR i) (bR j) = k)
    (hself : ∀ w, (∀ j, ∃ k : ℤ, E w (bR j) = k) → ∀ i, ∃ k : ℤ, bR.repr w i = k) :
    |(Matrix.of fun i j => E (bR i) (bR j)).det| = 1 := by
  set G : Matrix ι ι ℝ := Matrix.of fun i j => E (bR i) (bR j) with hGdef
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  let C : Matrix ι ι ℝ := G⁻¹
  have hCG : C * G = 1 := Matrix.nonsing_inv_mul G hunit
  let w : ι → V := fun i => ∑ k, C i k • bR k
  have hw : ∀ i j, E (w i) (bR j) = (1 : Matrix ι ι ℝ) i j := by
    intro i j
    rw [← hCG, Matrix.mul_apply]
    simp [w, hGdef]
  have hCint : ∀ i k, ∃ n : ℤ, C i k = n := by
    intro i k
    obtain ⟨n, hn⟩ := hself (w i) (fun j => by
      rw [hw, Matrix.one_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩) k
    refine ⟨n, ?_⟩
    rw [← hn]
    simp [w, Finsupp.single_apply]
  choose Cz hCz using hCint
  choose Gz hGz using hint
  have hmul : (Matrix.of Cz) * (Matrix.of Gz) = 1 := by
    have : ((Matrix.of Cz) * (Matrix.of Gz)).map (Int.castRingHom ℝ) = (1 : Matrix ι ι ℤ).map (Int.castRingHom ℝ) := by
      rw [Matrix.map_mul, Matrix.map_one _ (by simp) (by simp), ← hCG]
      congr 1
      · ext i j; simp [hCz]
      · ext i j; simp [hGdef, hGz]
    exact Matrix.map_injective (Int.cast_injective) this
  have hu : IsUnit (Matrix.of Gz).det :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one])
  have hGm : G = (Matrix.of Gz).map (Int.castRingHom ℝ) := by
    ext i j; simp [hGdef, hGz]
  have hd : G.det = (((Matrix.of Gz).det : ℤ) : ℝ) := by
    rw [hGm]
    exact ((Int.castRingHom ℝ).map_det _).symm
  rw [hd]
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
end GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
