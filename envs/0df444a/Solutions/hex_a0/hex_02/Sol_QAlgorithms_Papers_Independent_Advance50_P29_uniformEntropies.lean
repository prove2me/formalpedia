-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.uniformEntropies
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:43:52.429254+00:00
-- url     : https://prove2.me/submissions/40632d82-c2b1-41f3-b10b-1d891321a855

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

open Matrix
open scoped ComplexConjugate
namespace Exchange
attribute [local instance] Classical.decEq
variable {K F X : Type*} [Fintype K] [Fintype F] [Fintype X] [DecidableEq K] [DecidableEq F]

def g (z : ℂ) : ℝ := z.re * Real.logb 2 z.re

lemma spectral (M : Matrix K K ℂ) (h : M.IsHermitian) :
    vnEntropy M = -((M.charpoly.roots.map g).sum) := by
  let V : Matrix K K ℂ := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh (f : ℝ → ℝ) : cfc f M =
      V * diagonal (fun i => (f (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum,
    h.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map,Function.comp_def,g,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re]
  rfl

lemma gram (M : Matrix K F ℂ) :
    vnEntropy (M * Mᴴ) = vnEntropy (Mᴴ * M) := by
  rw [spectral _ (isHermitian_mul_conjTranspose_self _),
    spectral _ (isHermitian_conjTranspose_mul_self _)]
  have h := charpoly_mul_comm' M Mᴴ
  have r := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (charpoly_monic _).ne_zero),Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero _ Polynomial.X_ne_zero) (charpoly_monic _).ne_zero)] at r
  have e := congrArg (fun a : Multiset ℂ => (a.map g).sum) r
  have hz : g 0 = 0 := by simp [g]
  have zeros (n : ℕ) : ((n • ({0} : Multiset ℂ)).map g).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [hz]
  simpa [zeros] using e

lemma diagEnt (p : L → ℝ) : vnEntropy (diagonal (fun i => (p i:ℂ))) = shannon p := by
  have h : (diagonal (fun i => (p i:ℂ))).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext; simp [← starRingEnd_apply])
  have ne := (charpoly_monic (diagonal (fun i => (p i:ℂ)))).ne_zero
  rw [charpoly_diagonal] at ne
  rw [spectral _ h,Matrix.charpoly_diagonal,Polynomial.roots_prod _ _ ne]
  simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map,g,shannon,
    Function.comp_def,Complex.ofReal_re]
  rfl

def factor (I : Type) [Fintype I] : ℂ := (Real.sqrt (Fintype.card I : ℝ)⁻¹ : ℂ)
lemma mixedSqrt (I : Type) [Fintype I] [DecidableEq I] :
    cfc Real.sqrt (mixed I) = factor I • (1 : Matrix I I ℂ) := by
  have alg (r : ℝ) : algebraMap ℝ (Matrix I I ℂ) r = (r:ℂ) • (1 : Matrix I I ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Complex.real_smul]
  have he : mixed I = algebraMap ℝ (Matrix I I ℂ) (Fintype.card I:ℝ)⁻¹ := by rw [alg]; simp [mixed]
  rw [he,cfc_algebraMap,alg]; rfl

def columns (A : L → Matrix J I ℂ) : Matrix (I × J) L ℂ :=
  Matrix.of fun p k => factor I * A k p.2 p.1

lemma state (A : L → Matrix J I ℂ) :
    idTensorSuperop (R := I) (krausApply A) (pureDensity (densityPurification (mixed I))) =
    columns A * (columns A)ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,pureDensity,densityPurification,mixedSqrt,Matrix.smul_apply,
    smul_eq_mul,columns,Matrix.one_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [apply_ite,ite_mul]
  ring

lemma scale (I : Type) [Fintype I] :
    star (factor I) * factor I = (Fintype.card I:ℂ)⁻¹ := by
  simp only [factor,← starRingEnd_apply,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]

lemma dot (A : L → Matrix J I ℂ) (i j : L) :
    ((columns A)ᴴ * columns A) i j = ((A i)ᴴ * A j).trace * (Fintype.card I:ℂ)⁻¹ := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,columns,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Finset.sum_mul,star_mul]
  rw [← scale]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pos (X : Matrix J I ℂ) : 0 ≤ (Xᴴ * X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

lemma diagonalGram (A : L → Matrix J I ℂ) (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0) :
    (columns A)ᴴ * columns A = diagonal (fun i => (krausWeight A i:ℂ)) := by
  ext i j
  rw [dot,Matrix.diagonal_apply]
  split_ifs with h
  · subst j
    have he : (((A i)ᴴ*A i).trace.re:ℂ) = ((A i)ᴴ*A i).trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp (pos (A i))).2
    simp [krausWeight,he,div_eq_mul_inv]
  · rw [ho i j h,zero_mul]
end Exchange

theorem solution [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hu : UniformKraus A)
    (huni : NormalizedUnital (krausApply A)) :
    exchangeEntropy (krausApply A) (mixed I) = Real.logb 2 (Fintype.card L : ℝ) ∧
    vnEntropy (krausApply A (mixed I)) = Real.logb 2 (Fintype.card J : ℝ) ∧
    coherentInformation (krausApply A) (mixed I) =
      Real.logb 2 (Fintype.card J : ℝ) - Real.logb 2 (Fintype.card L : ℝ) := by
  have ent (K : Type) [Fintype K] [Nonempty K] :
      shannon (fun _ : K => (Fintype.card K : ℝ)⁻¹) = Real.logb 2 (Fintype.card K : ℝ) := by
    simp only [shannon,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (by positivity : (Fintype.card K : ℝ) ≠ 0),one_mul,Real.logb_inv,neg_neg]
  have e : exchangeEntropy (krausApply A) (mixed I) = Real.logb 2 (Fintype.card L : ℝ) := by
    have hw : krausWeight A = fun _ : L => (Fintype.card L:ℝ)⁻¹ := funext hu.2.2
    rw [exchangeEntropy,Exchange.state,Exchange.gram,Exchange.diagonalGram A hu.2.1,
      Exchange.diagEnt,hw,ent]
  have j : vnEntropy (krausApply A (mixed I)) = Real.logb 2 (Fintype.card J : ℝ) := by
    have hj : mixed J = Matrix.diagonal (fun _ : J => (↑((Fintype.card J:ℝ)⁻¹):ℂ)) := by
      ext a b
      by_cases h : a=b <;> simp [mixed,Matrix.one_apply,Matrix.diagonal_apply,h]
    rw [show krausApply A (mixed I) = mixed J from huni,hj,Exchange.diagEnt,ent]
  exact ⟨e,j,congrArg₂ (· - ·) j e⟩

end
