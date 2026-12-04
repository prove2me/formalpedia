-- Prove2me | solution 1 for PositivityTheory.RgBcC.wedgeDer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:03:09.689044+00:00
-- url     : https://prove2.me/submissions/bde92c30-54ea-4897-bb0b-6067b71cd6e1

import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
import Definitions.hex_7c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry


noncomputable section

open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
open PositivityTheory.RgTw (Mat G)

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.VerifiedPublication

theorem contDiff_entry {n : ℕ} (i j : Fin n) : ContDiff ℝ ∞ (fun y : Mat n => y i j) :=
  contDiff_apply_apply ℝ ℂ i j

theorem contDiff_det {n : ℕ} {M : Mat n → Mat n} (hM : ∀ i j, ContDiff ℝ ∞ (fun y => M y i j)) :
    ContDiff ℝ ∞ (fun y => (M y).det) := by
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_prod fun i _ => hM _ _

theorem contDiff_adjugate_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ∞ (fun y : Mat n => y.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det fun a b => ?_
  by_cases h : a = j
  · subst h
    simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne h] using contDiff_entry a b

theorem contDiffOn_inv {n : ℕ} : ContDiffOn ℝ ∞ (fun y : Mat n => y⁻¹) (GLs n) := by
  have hd : ContDiffOn ℝ ∞ (fun y : Mat n => (y.det)⁻¹) (GLs n) :=
    (contDiff_det (M := id) contDiff_entry).contDiffOn.inv (fun y hy => hy)
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  refine (hd.mul (contDiff_adjugate_entry i j).contDiffOn).congr fun y _ => ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv]

end GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.VerifiedPublication
namespace PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
open Cxa
theorem verifiedPublicationCfApply {n : ℕ} (H : Mat n) (m : Md n) : cf n H m = (((H * hbM m).trace.re : ℝ) : ℂ) := rfl
end PositivityTheory.RgBcC
end


noncomputable section

open Matrix
open scoped ComplexConjugate

namespace PositivityTheory.RgBcC.Cxa

open PositivityTheory.RgTw (Mat hb)

variable {n : ℕ}

theorem checkedPub_trace_single_mul_single (a b c d : Fin n) (x y : ℂ) :
    (single a b x * single c d y).trace = if b = c ∧ a = d then x * y else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  by_cases h1 : a = d <;> by_cases h2 : b = c <;> simp [h1, h2]

theorem checkedPub_sq_inv_sqrt_two : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem checkedPub_hb_herm (p : Fin n × Fin n) : (hb p).IsHermitian := by
  unfold PositivityTheory.RgTw.hb
  split_ifs with h1 h2
  · rw [h1]
    simp [IsHermitian, conjTranspose_single]
  · simp [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_single, add_comm]
  · simp [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_single]
    rw [← smul_neg, neg_sub]

theorem checkedPub_hb_ortho (p q : Fin n × Fin n) : (hb p * hb q).trace = if p = q then 1 else 0 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  have s2 := checkedPub_sq_inv_sqrt_two
  simp only [PositivityTheory.RgTw.hb, Prod.mk.injEq]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 <;>
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    trace_add, trace_sub, trace_smul, checkedPub_trace_single_mul_single, smul_eq_mul] <;>
  simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at * <;>
  split_ifs <;>
  (try (exfalso; omega)) <;>
  (try simp) <;>
  (try ring_nf) <;>
  first
  | linear_combination 2 * s2
  | linear_combination 2 * s2 - 2 * ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * Complex.I_sq

theorem checkedPub_trace_mul_single (D : Mat n) (a b : Fin n) (c : ℂ) : (D * single a b c).trace = D b a * c := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem checkedPub_hbM_eq (m : Md n) : hbM m = hb (finProdFinEquiv.symm m) := rfl

theorem checkedPub_eq_zero_of_trace (D : Mat n) (h : ∀ p, (D * hb p).trace = 0) : D = 0 := by
  have hs : ((Real.sqrt 2 : ℂ))⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
    norm_num
  have hdiag : ∀ i, D i i = 0 := by
    intro i
    have e := h (i, i)
    simp only [PositivityTheory.RgTw.hb, if_true, checkedPub_trace_mul_single, mul_one] at e
    exact e
  have key : ∀ i j : Fin n, i < j → D i j = 0 ∧ D j i = 0 := by
    intro i j hij
    have e1 := h (i, j)
    have e2 := h (j, i)
    simp only [PositivityTheory.RgTw.hb, ne_of_lt hij, (ne_of_lt hij).symm, not_lt_of_gt hij, hij, if_false, if_true,
      Matrix.mul_smul, trace_smul, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, checkedPub_trace_mul_single,
      smul_eq_mul, mul_one] at e1 e2
    have f1 : D j i + D i j = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have f2 : D i j - D j i = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs Complex.I_ne_zero)
    constructor
    · linear_combination (f1 + f2) / 2
    · linear_combination (f1 - f2) / 2
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (key i j hij).1
  · subst hij
    exact hdiag i
  · exact (key j i hij).2

theorem checkedPub_trace_re_of_herm {A B : Mat n} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  rw [← Complex.conj_eq_iff_re]
  have h := Matrix.trace_conjTranspose (A * B)
  rw [conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm] at h
  exact h.symm

theorem checkedPub_herm_sandwich (x M : Mat n) (hM : M.IsHermitian) : (x * M * xᴴ).IsHermitian := by
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]

end PositivityTheory.RgBcC.Cxa

namespace PositivityTheory.RgBcC

open PositivityTheory.RgTw (Mat hb)
open Cxa

theorem checkedPub_hbOrtho : HbOrtho := by
  intro n
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · rw [checkedPub_hbM_eq, checkedPub_hbM_eq, checkedPub_hb_ortho]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [checkedPub_hbM_eq]
    exact checkedPub_hb_herm _

end PositivityTheory.RgBcC
end


noncomputable section

open Matrix
open scoped ComplexConjugate

namespace PositivityTheory.RgBcC

open PositivityTheory.RgTw (Mat hb)
open Cxa

theorem checkedPub_cf_apply {n : ℕ} (H : Mat n) (m : Md n) : cf n H m = (((H * hbM m).trace.re : ℝ) : ℂ) := rfl

private theorem checkedPub_cf_eq_trace_mul_hbM_of_isHermitian {n : ℕ} (H : Mat n) (hH : H.IsHermitian) (m : Md n) :
    cf n H m = (H * hbM m).trace := by
  rw [checkedPub_cf_apply]
  exact checkedPub_trace_re_of_herm hH (by rw [checkedPub_hbM_eq]; exact checkedPub_hb_herm _)

theorem checkedPub_hbExp : HbExp := by
  intro n H hH
  have key : ∀ p : Fin n × Fin n, trace ((H - ∑ m : Md n, cf n H m • hbM m) * hb p) = 0 := by
    intro p
    rw [sub_mul, trace_sub, Finset.sum_mul, trace_sum]
    simp_rw [smul_mul_assoc, trace_smul]
    rw [← finProdFinEquiv.sum_comp]
    simp only [checkedPub_hbM_eq, Equiv.symm_apply_apply, checkedPub_hb_ortho, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ _), checkedPub_cf_eq_trace_mul_hbM_of_isHermitian H hH, checkedPub_hbM_eq,
      Equiv.symm_apply_apply, sub_self]
  exact (sub_eq_zero.mp (checkedPub_eq_zero_of_trace _ key))

theorem checkedPub_cfPair : CfPair := by
  intro n H H' hH hH'
  conv_rhs => rw [checkedPub_hbExp n H' hH']
  rw [Matrix.mul_sum, trace_sum]
  simp_rw [mul_smul_comm, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [checkedPub_cf_eq_trace_mul_hbM_of_isHermitian H hH m, mul_comm]

theorem checkedPub_cf_sandwich {n : ℕ} (x K : Mat n) (hK : K.IsHermitian) (p : Md n) :
    cf n (x * K * xᴴ) p = ∑ r, cf n K r * cf n (x * hbM r * xᴴ) p := by
  have hM : ∀ r : Md n, (hbM r).IsHermitian := fun r => by rw [checkedPub_hbM_eq]; exact checkedPub_hb_herm _
  rw [checkedPub_cf_eq_trace_mul_hbM_of_isHermitian _ (checkedPub_herm_sandwich x K hK) p]
  conv_lhs => rw [checkedPub_hbExp n K hK]
  rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, trace_sum]
  simp_rw [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [checkedPub_cf_eq_trace_mul_hbM_of_isHermitian _ (checkedPub_herm_sandwich x _ (hM r)) p]

theorem checkedPub_mtLaws : MtLaws := by
  intro n
  have hM : ∀ r : Md n, (hbM r).IsHermitian := fun r => by rw [checkedPub_hbM_eq]; exact checkedPub_hb_herm _
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p q
    show (cf n) (1 * hbM q * (1 : Mat n)ᴴ) p = (1 : Matrix (Md n) (Md n) ℂ) p q
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, checkedPub_cf_eq_trace_mul_hbM_of_isHermitian _ (hM q), checkedPub_hbM_eq, checkedPub_hbM_eq,
      checkedPub_hb_ortho, Matrix.one_apply]
    by_cases h : p = q
    · subst h
      simp
    · have h' : finProdFinEquiv.symm q ≠ finProdFinEquiv.symm p := fun e => h (finProdFinEquiv.symm.injective e).symm
      rw [if_neg h', if_neg h]
  · intro x y
    ext p q
    rw [Matrix.mul_apply]
    show (cf n) (x * y * hbM q * (x * y)ᴴ) p = ∑ r, (cf n) (x * hbM r * xᴴ) p * (cf n) (y * hbM q * yᴴ) r
    have e : x * y * hbM q * (x * y)ᴴ = x * (y * hbM q * yᴴ) * xᴴ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, checkedPub_cf_sandwich x _ (checkedPub_herm_sandwich y _ (hM q)) p]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro x H hH
    ext p
    simp only [Matrix.mulVec, dotProduct]
    rw [checkedPub_cf_sandwich x H hH p]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro x H hH
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hs : (xᴴ * H * x).IsHermitian := by
      have := checkedPub_herm_sandwich xᴴ H hH
      rwa [conjTranspose_conjTranspose] at this
    refine Eq.trans (checkedPub_cfPair n (x * hbM p * xᴴ) H (checkedPub_herm_sandwich _ _ (hM p)) hH) ?_
    rw [checkedPub_cf_eq_trace_mul_hbM_of_isHermitian _ hs p, Matrix.mul_assoc (x * hbM p), trace_mul_comm (x * hbM p)]
    simp only [Matrix.mul_assoc]

end PositivityTheory.RgBcC
end


noncomputable section

open Matrix
open scoped ComplexConjugate ContDiff

namespace PositivityTheory.RgBcC.Cxa

open PositivityTheory.RgTw (Mat hb)

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {n : ℕ}

theorem checkedPub_matL_mul (f g : abelian₂ n →ₗ[ℂ] abelian₂ n) : matL n f * matL n g = matL n (f * g) := by
  unfold matL; exact (LinearMap.toMatrix_mul (fb n) f g).symm

theorem checkedPub_creL_anticomm (v w : Md n → ℂ) : creL n v * creL n w = -(creL n w * creL n v) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := (0 : QuadraticForm ℂ (Md n → ℂ))) v w
  simp only [QuadraticMap.polar, _root_.zero_apply, sub_zero, map_zero] at h
  have h' : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w = -(ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ v) :=
    eq_neg_of_add_eq_zero_left h
  simp only [creL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [checkedPub_matL_mul, checkedPub_matL_mul, ← map_neg]
  congr 1
  refine LinearMap.ext fun x => ?_
  change ExteriorAlgebra.ι ℂ v * (ExteriorAlgebra.ι ℂ w * x) = -(ExteriorAlgebra.ι ℂ w * (ExteriorAlgebra.ι ℂ v * x))
  rw [← mul_assoc, h', ← mul_assoc, neg_mul]

theorem checkedPub_sum_symm_anticomm {ι R : Type} [Fintype ι] [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    (T : ι → ι → ℂ) (hT : ∀ i j, T i j = T j i) (A : ι → R) (hA : ∀ i j, A i * A j = -(A j * A i)) :
    ∑ i, ∑ j, T i j • (A i * A j) = 0 := by
  have h : ∑ i, ∑ j, T i j • (A i * A j) = -(∑ i, ∑ j, T i j • (A i * A j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT j i, hA j i, smul_neg]
  have h2 : (2 : ℂ) • ∑ i, ∑ j, T i j • (A i * A j) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem checkedPub_hasDerivAt_entry {f : ℝ → Mat n} {f' : Mat n} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t := by
  constructor
  · intro h i j
    have hi := (hasDerivAt_pi.1 h) i
    exact (hasDerivAt_pi.1 hi) j
  · intro h
    exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j

theorem checkedPub_hasDerivAt_matmul {f g : ℝ → Mat n} {f' g' : Mat n} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s * g s) (f' * g t + f t * g') t := by
  rw [checkedPub_hasDerivAt_entry] at *
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    have := (hf i k).mul (hg k j)
    convert this using 1 <;> first | rfl | ring

theorem checkedPub_hasDerivAt_conjTranspose {f : ℝ → Mat n} {f' : Mat n} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s)ᴴ) f'ᴴ t := by
  rw [checkedPub_hasDerivAt_entry] at *
  intro i j
  simpa [Matrix.conjTranspose_apply] using (hf j i).star

theorem checkedPub_hasDerivAt_trace {f : ℝ → Mat n} {f' : Mat n} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).trace) f'.trace t := by
  rw [checkedPub_hasDerivAt_entry] at hf
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun i _ => hf i i

theorem checkedPub_hasDerivAt_re_ofReal {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => (((z s).re : ℝ) : ℂ)) ((z'.re : ℝ) : ℂ) t := by
  have h := ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt (x := z t)).comp_hasDerivAt t hz
  convert h using 1 <;> first | rfl | (funext s; rfl) | simp

theorem checkedPub_isOpen_GLs : IsOpen (GLs n) :=
  isOpen_ne_fun (continuous_id.matrix_det) continuous_const

theorem checkedPub_hasDerivAt_line (X : Mat n) : HasDerivAt (fun t : ℝ => (1 : Mat n) + t • X) X 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (1 : Mat n)
  rw [one_smul] at h
  exact h

theorem checkedPub_hasDerivAt_inv_line (X : Mat n) : HasDerivAt (fun t : ℝ => ((1 : Mat n) + t • X)⁻¹) (-X) 0 := by
  have h1 : (1 : Mat n) ∈ GLs n := by simp [GLs]
  have hdiff : DifferentiableAt ℝ (fun y : Mat n => y⁻¹) 1 :=
    ((GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.VerifiedPublication.contDiffOn_inv (n := n)).differentiableOn (by simp)).differentiableAt
      (checkedPub_isOpen_GLs.mem_nhds h1)
  have hm := checkedPub_hasDerivAt_line X
  have hc : HasDerivAt (fun t : ℝ => ((1 : Mat n) + t • X)⁻¹) (fderiv ℝ (fun y : Mat n => y⁻¹) 1 X) 0 := by
    have := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hm (by simp)
    exact this
  set c' := fderiv ℝ (fun y : Mat n => y⁻¹) 1 X
  have hprod := checkedPub_hasDerivAt_matmul hm hc
  simp only [zero_smul, add_zero, inv_one, Matrix.mul_one, Matrix.one_mul] at hprod
  have hev : (fun t : ℝ => ((1 : Mat n) + t • X) * ((1 : Mat n) + t • X)⁻¹) =ᶠ[nhds 0] fun _ => (1 : Mat n) := by
    have hcont : Continuous fun t : ℝ => ((1 : Mat n) + t • X).det :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    have h0 : ((1 : Mat n) + (0 : ℝ) • X).det ≠ 0 := by simp
    filter_upwards [hcont.continuousAt.eventually_ne h0] with t ht
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht)
  have hconst : HasDerivAt (fun t : ℝ => ((1 : Mat n) + t • X) * ((1 : Mat n) + t • X)⁻¹) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : Mat n)).congr_of_eventuallyEq hev
  have e := hprod.unique hconst
  have : c' = -X := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact e
  rw [this] at hc
  exact hc

theorem checkedPub_hasDerivAt_entry' {ι : Type} [Fintype ι] {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t := by
  constructor
  · intro h i j
    have hi := (hasDerivAt_pi.1 h) i
    exact (hasDerivAt_pi.1 hi) j
  · intro h
    exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j

theorem checkedPub_hasDerivAt_Mt_curve (X : Mat n) (hX : X.IsHermitian) :
    HasDerivAt (fun t : ℝ => (Mt (((1 : Mat n) + t • X)⁻¹))ᵀ)
      (Matrix.of fun r s => -((((X * hbM r * hbM s + hbM r * X * hbM s).trace).re : ℝ) : ℂ)) 0 := by
  rw [checkedPub_hasDerivAt_entry']
  intro r s
  simp only [Matrix.transpose_apply, Mt, checkedPub_cf_apply, Matrix.of_apply]
  have hc := checkedPub_hasDerivAt_inv_line X
  have hA := checkedPub_hasDerivAt_matmul hc (hasDerivAt_const (0 : ℝ) (hbM r))
  have hB := checkedPub_hasDerivAt_matmul hA (checkedPub_hasDerivAt_conjTranspose hc)
  have hP := checkedPub_hasDerivAt_matmul hB (hasDerivAt_const (0 : ℝ) (hbM s))
  have hR := checkedPub_hasDerivAt_re_ofReal (checkedPub_hasDerivAt_trace hP)
  convert hR using 1
  simp only [zero_smul, add_zero, inv_one, Matrix.mul_zero, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_mul, Matrix.conjTranspose_neg, hX.eq, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add,
    Matrix.trace_neg, Complex.add_re, Complex.neg_re]
  push_cast
  ring

theorem checkedPub_cf_hbM (m : Md n) : cf n (hbM m) = Pi.single m 1 := by
  funext m'
  rw [checkedPub_cf_apply, (checkedPub_hbOrtho n).1, Pi.single_apply]
  by_cases h : m = m'
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

end PositivityTheory.RgBcC.Cxa

namespace PositivityTheory.RgBcC

open PositivityTheory.RgTw (Mat hb)
open Cxa

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem _root_.solution (hG : GamDer) : WedgeDer := by
  intro n
  obtain ⟨hC, hD⟩ := hG n
  by_cases hd : DifferentiableAt ℝ (fun x : Mat n => gamM (Mt x⁻¹)ᵀ) 1
  · have key : ∀ X : Mat n, X.IsHermitian →
        fderiv ℝ (fun x : Mat n => gamM (Mt x⁻¹)ᵀ) 1 X = ∑ r, ∑ s,
          (-((((X * hbM r * hbM s + hbM r * X * hbM s).trace).re : ℝ) : ℂ)) •
            (creL n (Pi.single r 1) * annL n (Pi.single s 1)) := by
      intro X hX
      have h1 : HasDerivAt (fun t : ℝ => gamM (Mt (((1 : Mat n) + t • X)⁻¹))ᵀ)
          (fderiv ℝ (fun x : Mat n => gamM (Mt x⁻¹)ᵀ) 1 X) 0 :=
        hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (checkedPub_hasDerivAt_line X) (by simp)
      have hg1 : (Mt ((1 : Mat n))⁻¹)ᵀ = 1 := by rw [inv_one, (checkedPub_mtLaws n).1, Matrix.transpose_one]
      have hgam : HasFDerivAt (gamM (n := n)) (fderiv ℂ (gamM (n := n)) 1) 1 :=
        (hC.differentiable (by simp) 1).hasFDerivAt
      have h2 := (hgam.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) (checkedPub_hasDerivAt_Mt_curve X hX)
        (by simp only [zero_smul, add_zero]; exact hg1.symm)
      rw [h1.unique h2]
      show (fderiv ℂ gamM 1) _ = _
      rw [hD]
      simp only [Matrix.of_apply]
    have hre : ∀ p : Fin n × Fin n, hb p = hbM (finProdFinEquiv p) := fun p => by simp [hbM]
    have hsum : ∑ p : Fin n × Fin n, creL n (cf n (hb p)) * fderiv ℝ (fun x : Mat n => gamM (Mt x⁻¹)ᵀ) 1 (hb p) =
        ∑ m : Md n, creL n (Pi.single m 1) * fderiv ℝ (fun x : Mat n => gamM (Mt x⁻¹)ᵀ) 1 (hbM m) := by
      rw [← finProdFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hre p, checkedPub_cf_hbM]
    rw [hsum]
    have hterm : ∀ m : Md n, creL n (Pi.single m 1) * fderiv ℝ (fun x : Mat n => gamM (Mt x⁻¹)ᵀ) 1 (hbM m) =
        ∑ r, ∑ s, (-((((hbM m * hbM r * hbM s + hbM r * hbM m * hbM s).trace).re : ℝ) : ℂ)) •
          (creL n (Pi.single m 1) * creL n (Pi.single r 1) * annL n (Pi.single s 1)) := by
      intro m
      rw [key _ ((checkedPub_hbOrtho n).2 m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_smul_comm]
      congr 1
      rw [mul_assoc]
    simp only [hterm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hz := checkedPub_sum_symm_anticomm (fun m r' => -((((hbM m * hbM r' * hbM s + hbM r' * hbM m * hbM s).trace).re : ℝ) : ℂ))
      (fun i j => by rw [add_comm]) (fun m => creL n (Pi.single m 1)) (fun i j => checkedPub_creL_anticomm _ _)
    simp only [← smul_mul_assoc] at hz
    simp only [← smul_mul_assoc, ← Finset.sum_mul]
    rw [hz, zero_mul]
  · simp [fderiv_zero_of_not_differentiableAt hd]

end PositivityTheory.RgBcC
end
