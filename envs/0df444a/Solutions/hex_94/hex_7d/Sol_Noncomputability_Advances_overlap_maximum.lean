-- Prove2me | solution 1 for Noncomputability.Advances.overlap_maximum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:14:10.555939+00:00
-- url     : https://prove2.me/submissions/7c5222dd-feaf-47e0-a35a-f83e9efe21e0

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_66.hex_80.Def_NCInterfaces

/- Manuscript.Attainment -/
section
/-! # Attainment of the overlap at every blocklength

A normalized trial vector with bounded Schmidt rank ranges over a compact set.
Projecting a maximizer and normalizing gives an input that attains the same
value in the spectral formulation.
-/
noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix

private theorem closed_rank_budget {E B : Type} [Fintype E] [Fintype B] (K : ℕ) :
    IsClosed {y : E × B → ℂ | (reshape y).rank ≤ K} := by
  classical
  let A : (E × B → ℂ) →ₗ[ℂ] Matrix E B ℂ :=
    { toFun := reshape, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L : (E × B → ℂ) →ₗ[ℂ] ((B → ℂ) →L[ℂ] (E → ℂ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin'.toLinearMap.comp A)
  have h := (isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := B → ℂ) (F := E → ℂ)
    (K+1)).preimage L.continuous_of_finiteDimensional
  rw [← isOpen_compl_iff]
  convert h using 1
  ext y
  change ¬ (reshape y).rank ≤ K ↔ (↑(K+1 : ℕ) : Cardinal) ≤ (reshape y).mulVecLin.rank
  rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le, not_le]
  exact Nat.succ_le_iff.symm

private theorem compact_trial {E B : Type} [Fintype E] [Fintype B] (K : ℕ) :
    IsCompact {y : E × B → ℂ | (∑ i, Complex.normSq (y i)) = 1 ∧ (reshape y).rank ≤ K} := by
  have hc : Continuous fun y : E × B → ℂ => ∑ i, Complex.normSq (y i) :=
    continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  refine (isCompact_closedBall (0 : E × B → ℂ) 1).of_isClosed_subset
    ((isClosed_eq hc continuous_const).inter (closed_rank_budget K)) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : Complex.normSq (y i) ≤ 1 :=
    (Finset.single_le_sum (f := fun j => Complex.normSq (y j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans_eq hy.1
  rw [Complex.normSq_eq_norm_sq] at hi
  nlinarith

/-- The squared projection norm attains the spectral supremum over the
entire rank-constrained unit sphere. -/
theorem overlap_maximum (T : Channel) (R : ℝ) (n : ℕ) :
    IsGreatest {x : ℝ | ∃ y : PairWords (Fin T.output) (Fin T.env) (n+1) → ℂ,
      (∑ i, Complex.normSq (y i)) = 1 ∧ (Matrix.of fun i j => y (i,j)).rank ≤ rankBudget R n ∧
      x = ∑ i, Complex.normSq ((wordMatrix (fun _ =>
        (let V : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
          Matrix.of fun p j => T.kraus.kraus p.2 p.1 j
         V * Vᴴ)) *ᵥ y) i)} (overlap T R n) := by
  let I := PairWords (Fin T.output) (Fin T.env) (n+1)
  let P : Matrix I I ℂ := wordMatrix fun _ => rangeProj T
  let f (y : I → ℂ) := ∑ i, Complex.normSq ((P *ᵥ y) i)
  have hf : Continuous f := by
    unfold f
    refine continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp ?_
    change Continuous fun y : I → ℂ => ∑ j, P i j * y j
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  let S := {y : I → ℂ | (∑ i, Complex.normSq (y i)) = 1 ∧ (reshape y).rank ≤ rankBudget R n}
  have hs : S.Nonempty := by
    by_contra hempty
    apply (overlap_pos T R n).not_ge
    exact (overlap_le_iff T R n 0 le_rfl).mpr fun y hy hr =>
      (hempty ⟨y, hy, hr⟩).elim
  obtain ⟨y, hy, hm⟩ := (compact_trial _).exists_isMaxOn hs hf.continuousOn
  have hu := (overlap_le_iff T R n _ (overlap_pos T R n).le).mp le_rfl
  refine ⟨⟨y, hy.1, hy.2, le_antisymm ?_ (hu y hy.1 hy.2)⟩, ?_⟩
  · exact (overlap_le_iff T R n _ (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)).mpr
      fun z hz hr => hm (show z ∈ S from ⟨hz, hr⟩)
  · rintro _ ⟨z, hz, hr, rfl⟩
    exact hu z hz hr

open Noncomputability.Advances.Dilation

/-- A pure input on the whole block realizes the largest leading Schmidt mass. -/
theorem mass_maximum (T : Channel) (R : ℝ) (n : ℕ) :
    let N := positiveTensorPower T.kraus n
    IsGreatest {x : ℝ |
      ∃ (v : PositiveTensorIndex (Fin T.input) n → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (s : Finset (PositiveTensorIndex (Fin T.output) n)),
        s.card ≤ rankBudget R n ∧ x = ∑ i ∈ s, (N.output (pureState v hv)).weights i}
      (overlap T R n) := by
  intro N
  obtain ⟨y, hy, hr, he⟩ := (overlap_maximum T R n).1
  let z := asBlock (Fin T.output) (Fin T.env) n y
  let u := (iso N)ᴴ *ᵥ z
  have hu : energy u = overlap T R n := by
    rw [← energy_proj N z, ← proj_block, energy_block]
    exact he.symm
  have hz : energy z = 1 := (energy_block y).trans hy
  have hR : (reshape z).rank ≤ rankBudget R n := (rank_block y).trans_le hr
  obtain ⟨v, hv, eq⟩ := normalize u (hu.symm ▸ overlap_pos T R n)
  obtain ⟨s, hs, h⟩ := schmidt_upper _ (reshape z) _ (gram N v hv) _ hR
  rw [norm_dot, hz, Complex.ofReal_re, mul_one, pairing] at h
  have hdot : Complex.normSq (star u ⬝ᵥ v) = energy u := by
    conv_lhs => rw [eq, star_smul, smul_dotProduct, self_dot, hv]
    simp [Complex.normSq_ofReal, Real.mul_self_sqrt (energy_nonneg u)]
  refine ⟨⟨v, hv, s, hs, le_antisymm ?_ (mass_le_maxMass N _ v hv s hs)⟩, ?_⟩
  · exact hu.symm.trans_le (hdot.symm.trans_le h)
  · rintro _ ⟨v, hv, s, hs, rfl⟩
    exact mass_le_maxMass N _ v hv s hs

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix

theorem solution : ∀ (T : Channel) (R : ℝ) (n : ℕ),
    IsGreatest {x : ℝ | ∃ y : PairWords (Fin T.output) (Fin T.env) (n+1) → ℂ,
      (∑ i, Complex.normSq (y i)) = 1 ∧
      (Matrix.of fun i j => y (i,j)).rank ≤ rankBudget R n ∧
      x = ∑ i, Complex.normSq ((wordMatrix (fun _ =>
        (let V : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
          Matrix.of fun p j => T.kraus.kraus p.2 p.1 j
         V * Vᴴ)) *ᵥ y) i)} (overlap T R n) :=
  @Noncomputability.Advances.overlap_maximum
