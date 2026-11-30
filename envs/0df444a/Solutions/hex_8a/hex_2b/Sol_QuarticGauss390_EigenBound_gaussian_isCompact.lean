-- Prove2me | solution 1 for QuarticGauss390.EigenBound.gaussian_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:05.138513+00:00
-- url     : https://prove2.me/submissions/82b159be-d660-40ce-817b-5bb6b509a6b4

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian

open Matrix

namespace QG390Cpt
open QuarticGauss390.EigenBound

lemma state_norm_le {n : ℕ} {g : Vec n} (hg : IsState g) (i : Basis n) : ‖g i‖ ≤ 1 := by
  unfold IsState at hg
  have h1 : (star g ⬝ᵥ g).re = ∑ k, ‖g k‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show star (g k) = (starRingEnd ℂ) (g k) from rfl, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hg, Complex.one_re] at h1
  have : ‖g i‖ ^ 2 ≤ 1 := by
    rw [h1]
    exact Finset.single_le_sum (f := fun k => ‖g k‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (g i)]

lemma orth_entry_le {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i j : Fin m) : O i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 hO
  have hii := congrFun (congrFun h i) i
  simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, star_trivial, one_apply_eq]
    at hii
  have : O i j ^ 2 ≤ 1 := by
    rw [← hii]
    have := Finset.single_le_sum (f := fun k => O i k * O i k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ j)
    simpa [sq] using this
  constructor <;> nlinarith [sq_nonneg (O i j)]

lemma cont_rotAnn {n : ℕ} (C : CAR n) (j : Fin n) :
    Continuous (fun p : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ × Vec n =>
      rotAnnihilation C p.1 j *ᵥ p.2) := by
  have hent : ∀ a i, Continuous fun p : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ × Vec n =>
      ((p.1 a i : ℝ) : ℂ) := fun a i =>
    Complex.continuous_ofReal.comp ((continuous_apply_apply a i).comp continuous_fst)
  have hsum : ∀ a, Continuous fun p : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ × Vec n =>
      rotMajorana C p.1 a := fun a => by
    unfold rotMajorana
    exact continuous_finset_sum _ fun i _ => (hent a i).smul continuous_const
  unfold rotAnnihilation
  have h1 : Continuous fun p : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ × Vec n =>
      (1 / 2 : ℂ) • (rotMajorana C p.1 (evenIdx j) + Complex.I • rotMajorana C p.1 (oddIdx j)) :=
    ((hsum _).add ((hsum _).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  exact Continuous.matrix_mulVec h1 continuous_snd

end QG390Cpt

open QuarticGauss390.EigenBound QG390Cpt in
theorem solution {n : ℕ} (C : CAR n) :
    IsCompact {g : Vec n | IsGaussian C g} := by
  set T : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ × Vec n) :=
    {p | p.1ᵀ * p.1 = 1 ∧ star p.2 ⬝ᵥ p.2 = 1 ∧ ∀ j : Fin n, rotAnnihilation C p.1 j *ᵥ p.2 = 0}
  have hmem : ∀ O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ ↔ Oᵀ * O = 1 := by
    intro O
    rw [Matrix.mem_orthogonalGroup_iff']
  have hset : {g : Vec n | IsGaussian C g} = Prod.snd '' T := by
    ext g
    constructor
    · rintro ⟨hs, O, hO, hann⟩
      exact ⟨(O, g), ⟨(hmem O).1 hO, hs, hann⟩, rfl⟩
    · rintro ⟨⟨O, g'⟩, ⟨hO, hs, hann⟩, rfl⟩
      exact ⟨hs, O, (hmem O).2 hO, hann⟩
  rw [hset]
  refine IsCompact.image ?_ continuous_snd
  have hK1 : IsCompact (Set.univ.pi fun _ : Fin (2 * n) => Set.univ.pi fun _ : Fin (2 * n) =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hK2 : IsCompact (Set.univ.pi fun _ : Basis n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (hK1.prod hK2) ?_ ?_
  · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_eq ((continuous_fst.matrix_transpose).matrix_mul continuous_fst)
        continuous_const
    · refine isClosed_eq ?_ continuous_const
      exact Continuous.dotProduct (continuous_snd.star) continuous_snd
    · have : {p : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ × Vec n |
          ∀ j : Fin n, rotAnnihilation C p.1 j *ᵥ p.2 = 0} =
          ⋂ j, {p | rotAnnihilation C p.1 j *ᵥ p.2 = 0} := by ext p; simp
      have hc : IsClosed (⋂ j, {p : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ × Vec n |
          rotAnnihilation C p.1 j *ᵥ p.2 = 0}) :=
        isClosed_iInter fun j => isClosed_eq (cont_rotAnn C j) continuous_const
      rw [← this] at hc
      exact hc
  · rintro ⟨O, g⟩ ⟨hO, hs, -⟩
    refine ⟨?_, ?_⟩
    · intro i _ j _
      exact orth_entry_le ((hmem O).2 hO) i j
    · intro i _
      simpa using state_norm_le hs i
