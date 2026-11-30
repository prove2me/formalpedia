-- Prove2me | solution 1 for SmallGainISS.OmegaPath.perron_step
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:32:38.814096+00:00
-- url     : https://prove2.me/submissions/b5357e8e-b1bc-48f6-82c3-455b5415ffe8

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Tactic.Linarith

open scoped Matrix.Norms.Operator NNReal ENNReal Topology
open Filter

open scoped NNReal
open Filter Topology
namespace SmallGainISS.OmegaPath

/-- §8.5, proof of Theorem 5.2 (i) (p. 27): a real matrix `G` with nonnegative entries whose
complex eigenvalues all have modulus `< 1` admits a vector `v > 0` (every component positive)
with `G v < v` (strict componentwise). -/
theorem _root_.solution {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hspec : ∀ z ∈ spectrum ℂ (G.map (algebraMap ℝ ℂ)), ‖z‖ < 1) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, G.mulVec v i < v i := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ => 1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  letI : NeZero n := ⟨hn⟩
  let Φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := (algebraMap ℝ ℂ).mapMatrix
  let C := Φ G
  have hr : spectralRadius ℂ C < (1 : ℝ≥0∞) := by
    apply spectrum.spectralRadius_lt_of_forall_lt C (r := 1)
    intro z hz
    exact_mod_cast hspec z hz
  have ha : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (‖C^k‖ ^ (1/(k:ℝ))) < 1 :=
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius C).eventually (Iio_mem_nhds hr)
  have hb : ∀ᶠ k : ℕ in atTop, 0 < k := eventually_gt_atTop 0
  obtain ⟨N,hNnorm,hN⟩ := (ha.and hb).exists
  have hnrm : ‖C^N‖ < 1 := by
    by_contra! hge
    have hOne := Real.one_le_rpow hge (by positivity : 0 ≤ 1/(N:ℝ))
    have hh := ENNReal.ofReal_le_ofReal hOne
    exact (not_le_of_gt hNnorm) (by simpa using hh)
  have hGpow (k : ℕ) : ∀ i j, 0 ≤ (G^k) i j := by
    induction k with
    | zero =>
      intro i j
      by_cases h : i = j <;> simp [Matrix.one_apply,h]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hG l j))
  have hCpow (k : ℕ) (i j : Fin n) : (C^k) i j = ((G^k) i j : ℂ) := by
    rw [show C^k = Φ (G^k) from (map_pow Φ G k).symm]
    rfl
  let w (k : ℕ) := (G^k).mulVec (fun _ => (1 : ℝ))
  have w_nonneg (k : ℕ) (i : Fin n) : 0 ≤ w k i := by
    simp only [w,Matrix.mulVec,dotProduct,mul_one]
    exact Finset.sum_nonneg (fun j _ => hGpow k i j)
  have w_zero (i : Fin n) : w 0 i = 1 := by simp [w,Matrix.one_mulVec]
  have w_small (i : Fin n) : w N i < 1 := by
    have hle : (∑ j, ‖(C^N) i j‖₊) ≤ ‖C^N‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i : Fin n => ∑ j, ‖(C^N) i j‖₊) (Finset.mem_univ i)
    have hl := NNReal.coe_le_coe.mpr hle
    simp only [NNReal.coe_sum,coe_nnnorm] at hl
    simp only [hCpow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hGpow N _ _)] at hl
    exact (by simpa only [w,Matrix.mulVec,dotProduct,mul_one] using hl : w N i ≤ ‖C^N‖).trans_lt hnrm
  let v : Fin n → ℝ := fun i => ∑ k ∈ Finset.range N, w k i
  refine ⟨v, ?_, ?_⟩
  · intro i
    have hone : 1 ≤ v i := by
      simpa only [v,w_zero] using
        (Finset.single_le_sum (f := fun k => w k i) (fun k _ => w_nonneg k i) (Finset.mem_range.mpr hN))
    linarith
  · intro i
    have hw (k : ℕ) : G.mulVec (w k) = w (k+1) := by
      unfold w
      rw [Matrix.mulVec_mulVec,pow_succ']
    have hshift : G.mulVec v i = ∑ k ∈ Finset.range N, w (k+1) i := by
      simp only [v,Matrix.mulVec,dotProduct,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact congrArg (fun f : Fin n → ℝ => f i) (hw k)
    have hsum := (Finset.sum_range_succ' (fun k => w k i) N).symm.trans
      (Finset.sum_range_succ (fun k => w k i) N)
    rw [← hshift,w_zero] at hsum
    change G.mulVec v i + 1 = v i + w N i at hsum
    linarith only [hsum,w_small i]


end SmallGainISS.OmegaPath
