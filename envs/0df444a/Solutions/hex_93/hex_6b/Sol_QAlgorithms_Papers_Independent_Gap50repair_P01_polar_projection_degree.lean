-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap50repair.P01.polar_projection_degree
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T05:20:13.879735+00:00
-- url     : https://prove2.me/submissions/cbb2f526-be2c-4ff7-a2b4-b55d59ac21f7

import Theorems.hex_d2.hex_94.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_complex_linearity_blocks
import Theorems.hex_f4.hex_8c.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_normalized_complex_determinant_degree
import Theorems.hex_34.hex_db.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_symplectic_polar_topology

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic canonicalJ)

private lemma j_eq_canonical (n : ℕ) : jMatrix n = canonicalJ n := by
  simp [jMatrix, omegaMatrix, canonicalJ, Matrix.fromBlocks_neg]

private lemma j_sq (n : ℕ) : jMatrix n * jMatrix n = -(1 : GroupedRealMatrix n) := by
  simp only [j_eq_canonical, canonicalJ, Matrix.fromBlocks_multiply, zero_mul, neg_mul,
    one_mul, add_zero, mul_neg, zero_add, mul_one, neg_zero]
  simpa only [Matrix.fromBlocks_neg, neg_zero] using
    congrArg Neg.neg (Matrix.fromBlocks_one (α := ℝ) (l := Fin n) (m := Fin n))

private lemma j_transpose (n : ℕ) : (jMatrix n)ᵀ = -jMatrix n := by
  simp [j_eq_canonical, canonicalJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

private lemma part_commutes {n : ℕ} (A : GroupedRealMatrix n) :
    CommutesWithComplexStructure (complexLinearPart A) := by
  simp only [CommutesWithComplexStructure, complexLinearPart, smul_mul_assoc,
    mul_smul_comm, sub_mul, mul_sub, mul_assoc, j_sq, mul_neg, mul_one, sub_neg_eq_add]
  rw [← mul_assoc (jMatrix n) (jMatrix n), j_sq, neg_mul, one_mul, add_comm, sub_neg_eq_add]

private lemma part_posDef {n : ℕ} {P : GroupedRealMatrix n} (hP : P.PosDef) :
    (complexLinearPart P).PosDef := by
  have hJ : (jMatrix n)ᴴ * jMatrix n = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, j_transpose, neg_mul, j_sq, neg_neg]
  have hu : IsUnit (jMatrix n) := (jMatrix n).isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_of_left_inverse hJ)
  have hconj := hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, j_transpose, neg_mul, neg_mul] at hconj
  rw [complexLinearPart, sub_eq_add_neg]
  exact (hP.add hconj).smul (by norm_num : (0 : ℝ) < 1 / 2)

private def groupedComplex {n : ℕ} (v : Coord n → ℝ) (i : Fin n) : ℂ :=
  (v (Sum.inl i) : ℂ) + Complex.I * (v (Sum.inr i) : ℂ)

private def splitComplex {n : ℕ} (z : Fin n → ℂ) : Coord n → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

private lemma groupedComplex_split {n : ℕ} (z : Fin n → ℂ) :
    groupedComplex (splitComplex z) = z := by
  funext i
  exact Complex.ext (by simp [groupedComplex, splitComplex])
    (by simp [groupedComplex, splitComplex])

private lemma action_mulVec {n : ℕ} {A : GroupedRealMatrix n}
    (hA : CommutesWithComplexStructure A) (v : Coord n → ℝ) :
    complexActionMatrix A *ᵥ groupedComplex v = groupedComplex (A *ᵥ v) := by
  have hblocks := complex_linearity_blocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
  obtain ⟨hD, hC⟩ := hblocks.1.mp (by rwa [Matrix.fromBlocks_toBlocks])
  have h := hblocks.2 hD hC (v ∘ Sum.inl) (v ∘ Sum.inr)
  have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
    funext i
    cases i <;> rfl
  rw [Matrix.fromBlocks_toBlocks, hv] at h
  exact h.symm

private lemma action_mul {n : ℕ} {A B : GroupedRealMatrix n}
    (hA : CommutesWithComplexStructure A) (hB : CommutesWithComplexStructure B) :
    complexActionMatrix (A * B) = complexActionMatrix A * complexActionMatrix B := by
  have hAB : CommutesWithComplexStructure (A * B) := by
    change (A * B) * jMatrix n = jMatrix n * (A * B)
    rw [mul_assoc, show B * jMatrix n = jMatrix n * B from hB,
      ← mul_assoc, show A * jMatrix n = jMatrix n * A from hA, mul_assoc]
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [← groupedComplex_split z, action_mulVec hAB]
  simp only [← Matrix.mulVec_mulVec, action_mulVec hB, action_mulVec hA]

private lemma action_transpose {n : ℕ} {A : GroupedRealMatrix n}
    (hA : CommutesWithComplexStructure A) :
    complexActionMatrix Aᵀ = (complexActionMatrix A)ᴴ := by
  have hblocks := complex_linearity_blocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
  have hC := (hblocks.1.mp (by rwa [Matrix.fromBlocks_toBlocks])).2
  ext i j
  have hji : A (Sum.inl j) (Sum.inr i) = -A (Sum.inr j) (Sum.inl i) := by
    have h := congrFun (congrFun hC j) i
    change A (Sum.inr j) (Sum.inl i) = -A (Sum.inl j) (Sum.inr i) at h
    linarith
  apply Complex.ext <;> simp [complexActionMatrix, hji]

private lemma action_one (n : ℕ) :
    complexActionMatrix (1 : GroupedRealMatrix n) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [complexActionMatrix, Matrix.one_apply, hij]

private lemma re_grouped_dot {n : ℕ} (v w : Coord n → ℝ) :
    (star (groupedComplex v) ⬝ᵥ groupedComplex w).re = v ⬝ᵥ w := by
  simp only [dotProduct, Fintype.sum_sum_type, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, groupedComplex, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.I_mul_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, neg_mul, sub_neg_eq_add,
    Finset.sum_add_distrib]

private lemma action_posDef {n : ℕ} {B : GroupedRealMatrix n}
    (hB : CommutesWithComplexStructure B) (hpos : B.PosDef) :
    (complexActionMatrix B).PosDef := by
  have hBt : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpos.isHermitian.eq
  have hherm : (complexActionMatrix B).IsHermitian := by
    rw [Matrix.IsHermitian, ← action_transpose hB, hBt]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hherm
  intro z hz
  have hv : splitComplex z ≠ 0 := by
    intro hv
    rw [← groupedComplex_split z, hv] at hz
    exact hz (by ext i; simp [groupedComplex])
  refine Complex.pos_iff.mpr ⟨?_, (hherm.im_star_dotProduct_mulVec_self z).symm⟩
  rw [← groupedComplex_split z, action_mulVec hB, re_grouped_dot]
  simpa only [star_trivial] using hpos.dotProduct_mulVec_pos hv

private lemma action_det_norm {n : ℕ} {U : GroupedRealMatrix n}
    (hU : IsOrthogonal U) (hS : IsSymplectic U) :
    CommutesWithComplexStructure U ∧ ‖complexActionDet U‖ = 1 := by
  have hleft : Uᵀ * U = 1 := hU
  have hright : U * Uᵀ = 1 := mul_eq_one_comm.mp hleft
  have hform : Uᵀ * jMatrix n * U = jMatrix n := by
    rw [j_eq_canonical]
    exact hS
  have hcomm : CommutesWithComplexStructure U := by
    change U * jMatrix n = jMatrix n * U
    calc
      U * jMatrix n = U * (Uᵀ * jMatrix n * U) := congrArg (U * ·) hform.symm
      _ = jMatrix n * U := by rw [← mul_assoc, ← mul_assoc, hright, one_mul]
  have ht : CommutesWithComplexStructure Uᵀ := by
    have h := congrArg Matrix.transpose hcomm
    change (U * jMatrix n)ᵀ = (jMatrix n * U)ᵀ at h
    simp only [Matrix.transpose_mul, j_transpose, neg_mul, mul_neg, neg_inj] at h
    exact h.symm
  have hunit := action_mul ht hcomm
  rw [hleft, action_one, action_transpose hcomm] at hunit
  have hdet := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => ‖M.det‖) hunit
  rw [Matrix.det_one, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, norm_one] at hdet
  refine ⟨hcomm, ?_⟩
  unfold complexActionDet
  nlinarith [norm_nonneg (complexActionMatrix U).det]

private lemma computed_polar_factors {n : ℕ} (hn : 1 ≤ n) {A : GroupedRealMatrix n}
    (hA : IsSymplectic A) :
    A = polarU A * polarP A ∧ (polarP A).PosDef ∧
      IsOrthogonal (polarU A) ∧ IsSymplectic (polarU A) := by
  obtain ⟨⟨U, P⟩, ⟨hUP, hU, hUS, hPt, hP, _, hPsq⟩, _⟩ :=
    ((symplectic_polar_topology hn).1 A hA).1
  have hex : ∃ Q : GroupedRealMatrix n, Qᵀ = Q ∧ Q.PosDef ∧ Q * Q = Aᵀ * A :=
    ⟨P, hPt, hP, hPsq⟩
  have hpolar : (polarP A).PosDef ∧ polarP A * polarP A = Aᵀ * A := by
    rw [polarP, dif_pos hex]
    exact (Classical.choose_spec hex).2
  have hp_eq : polarP A = P :=
    (CFC.sqrt_unique hpolar.2 hpolar.1.posSemidef.nonneg).symm.trans
      (CFC.sqrt_unique hPsq hP.posSemidef.nonneg)
  have hu_eq : polarU A = U := by
    rw [polarU, hp_eq, hUP, mul_assoc,
      Matrix.mul_nonsing_inv _ (P.isUnit_iff_isUnit_det.mp hP.isUnit), mul_one]
  rw [hu_eq, hp_eq]
  exact ⟨hUP, hP, hU, hUS⟩

private lemma normalizedDet_eq_polar {n : ℕ} (hn : 1 ≤ n) {A : GroupedRealMatrix n}
    (hA : IsSymplectic A) : normalizedDet A = complexActionDet (polarU A) := by
  obtain ⟨hfactor, hP, hUo, hUs⟩ := computed_polar_factors hn hA
  obtain ⟨hU, hnorm⟩ := action_det_norm hUo hUs
  have hp : complexLinearPart A = polarU A * complexLinearPart (polarP A) := by
    conv_lhs => rw [hfactor]
    unfold complexLinearPart
    simp only [mul_smul_comm, mul_sub, ← mul_assoc,
      show jMatrix n * polarU A = polarU A * jMatrix n from hU.symm]
  have hd : complexActionDet (complexLinearPart A) =
      complexActionDet (polarU A) * complexActionDet (complexLinearPart (polarP A)) := by
    unfold complexActionDet
    rw [hp, action_mul hU (part_commutes _), Matrix.det_mul]
  let d := complexActionDet (complexLinearPart (polarP A))
  have hdpos : 0 < d := (action_posDef (part_commutes _) (part_posDef hP)).det_pos
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hdpos
  have hreal : d = (d.re : ℂ) := Complex.ext (by simp) (by simpa using him.symm)
  have hnormd : (‖d‖ : ℂ) = d := by
    conv_lhs => rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]
    exact hreal.symm
  unfold normalizedDet
  rw [hd, norm_mul, hnorm, one_mul]
  change complexActionDet (polarU A) * d / (‖d‖ : ℂ) = _
  rw [hnormd, mul_div_cancel_right₀ _ hdpos.ne']

private lemma winding_congr_on {f g : ℝ → ℂ} {T : ℝ}
    (h : Set.EqOn f g (Set.Icc 0 T)) : winding f T = winding g T := by
  have hLift : IsWindingLift f T = IsWindingLift g T := by
    funext k
    apply propext
    constructor
    · rintro ⟨θ, hc, h0, hT, hθ⟩
      exact ⟨θ, hc, h0, hT, fun t ht => (h ht).symm.trans (hθ t ht)⟩
    · rintro ⟨θ, hc, h0, hT, hθ⟩
      exact ⟨θ, hc, h0, hT, fun t ht => (h ht).trans (hθ t ht)⟩
  unfold winding
  rw [hLift]

end QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Gap50repair.P01

/-- The polar unitary determinant computes the Conley–Zehnder index. -/
theorem solution {n : ℕ} (hn : 1 ≤ n)
    (p e : ℝ → GroupedRealMatrix n) (hp : IsAdmissible p 1) (he : IsExtension p e) :
    conleyZehnder p 1 = winding (fun t => complexActionDet (polarU (e t)) ^ 2) 2 := by
  refine (normalized_complex_determinant_degree hn p e hp he).2.trans (winding_congr_on ?_)
  intro t ht
  change normalizedDet (e t) ^ 2 = complexActionDet (polarU (e t)) ^ 2
  rw [normalizedDet_eq_polar hn (he.1.2 t ht)]
