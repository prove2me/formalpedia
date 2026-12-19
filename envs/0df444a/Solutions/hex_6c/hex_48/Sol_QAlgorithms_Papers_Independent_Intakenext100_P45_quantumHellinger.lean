-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P45.quantumHellinger
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T23:31:52.560015+00:00
-- url     : https://prove2.me/submissions/b48a7c70-e44b-458c-94bc-72876ab0a6cf

import Definitions.hex_85.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P45
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakenext100.P45
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
namespace Arc79
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

def term (w u v : ℝ) (s : ℝ) := w * Real.exp (u*(1-s) + v*s)
def curve (w u v : I → ℝ) (s : ℝ) := ∑ i, term (w i) (u i) (v i) s
def slope (w u v : I → ℝ) (s : ℝ) := ∑ i, term (w i) (u i) (v i) s * (v i - u i)
lemma differentiates (w u v : I → ℝ) (s : ℝ) :
    HasDerivAt (curve w u v) (slope w u v s) s := by
  apply HasDerivAt.fun_sum
  intro i _
  have e := ((((hasDerivAt_id' s).const_sub 1).const_mul (u i)).add
    ((hasDerivAt_id' s).const_mul (v i))).exp.const_mul (w i)
  unfold term
  convert e using 1 <;> try rfl
  all_goals simp only [Pi.add_apply] <;> ring
lemma tangent (w u v : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : ℝ) :
    curve w u v s + slope w u v s * (t-s) ≤ curve w u v t := by
  unfold curve slope
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((v i-u i)*(t-s)))
    (mul_nonneg (hw i) (Real.exp_pos (u i*(1-s) + v i*s)).le)
  rw [mul_assoc,mul_assoc (w i) (Real.exp _) (Real.exp _),← Real.exp_add,show u i*(1-s)+v i*s+(v i-u i)*(t-s) = u i*(1-t)+v i*t by ring] at q
  unfold term
  linarith
lemma curve_pos (w u v : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h : curve w u v 0 = 1) (s : ℝ) :
    0 < curve w u v s := by
  unfold curve term at *
  obtain ⟨i,hi,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
    ⟨i,hi,mul_pos (lt_of_le_of_ne (hw i) ?_) (Real.exp_pos _)⟩
  intro z; exact e (by rw [← z,zero_mul])
lemma optimum (w u v : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : curve w u v 0 = curve w u v 1) :
    (∀ s : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, curve w u v s ≤ curve w u v t) ↔
      slope w u v s = 0) ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, slope w u v s = 0 := by
  have hc : Continuous (curve w u v) := continuous_iff_continuousAt.mpr
    fun s => (differentiates w u v s).continuousAt
  obtain ⟨c,hi,hd⟩ := exists_deriv_eq_zero zero_lt_one hc.continuousOn he
  rw [(differentiates w u v c).deriv] at hd
  have hi' := Set.Ioo_subset_Icc_self hi
  have g (s : ℝ) (hs : slope w u v s = 0) (t : ℝ) : curve w u v s ≤ curve w u v t := by
    simpa only [hs,zero_mul,add_zero] using tangent w u v hw s t
  refine ⟨fun s => ⟨fun h => ?_,fun h t _ => g s h t⟩,c,hi',hd⟩
  have hmin : IsLocalMin (curve w u v) s :=
    Filter.Eventually.of_forall fun t => (h c hi').trans (g c hd t)
  rw [← (differentiates w u v s).deriv,hmin.deriv_eq_zero]

def sp (U : Mat I) (f : I → ℝ) := U * diagonal (fun i => (f i:ℂ)) * Uᴴ
lemma spMul (U : Mat I) (hu : Uᴴ * U = 1) (f g : I → ℝ) :
    sp U f * sp U g = sp U (fun i => f i * g i) := by
  unfold sp
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
    Matrix.mul_assoc U,diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]
lemma trPair (U V : Mat I) (f g : I → ℝ) :
    (sp U f * sp V g).trace =
      ((∑ ij : I × I, Complex.normSq ((Uᴴ*V) ij.1 ij.2) * f ij.1 * g ij.2 : ℝ):ℂ) := by
  let W := Uᴴ*V
  let F := diagonal (fun i => (f i:ℂ))
  let G := diagonal (fun i => (g i:ℂ))
  have eq : (sp U f * sp V g).trace = ((F*W*G)*Wᴴ).trace := by
    change (U * F * Uᴴ * (V * G * Vᴴ)).trace = _
    rw [Matrix.mul_assoc U F,Matrix.mul_assoc U,trace_mul_comm U]
    simp only [W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [eq,Matrix.trace,Fintype.sum_prod_type,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [F,G,mul_diagonal,diagonal_mul,conjTranspose_apply,W,Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self,starRingEnd_apply]
  ring
lemma spectrumData (X : Mat I) (hx : IsDensityMatrix X) (hi : IsUnit X) :
    ∃ (U : Mat I) (u : I → ℝ), Uᴴ*U = 1 ∧
      cfc Real.log X = sp U u ∧
      ∀ s : ℝ, positiveMatrixRpow X s = sp U (fun i => Real.exp (u i*s)) := by
  let h := hx.1.isHermitian
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  have l (f : ℝ → ℝ) : cfc f X = sp U (fun i => f (d i)) := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  refine ⟨U,fun i => Real.log (d i),h.eigenvectorUnitary.property.1,l _,fun s => ?_⟩
  have hd (i : I) : 0 < d i := (hx.1.posDef_iff_isUnit.mpr hi).eigenvalues_pos i
  rw [positiveMatrixRpow,l]
  simp only [Real.rpow_def_of_pos (hd _)]
lemma ends (X : Mat I) (hx : IsDensityMatrix X) :
    positiveMatrixRpow X 0 = 1 ∧ positiveMatrixRpow X 1 = X := by
  have h : IsSelfAdjoint X := hx.1.isHermitian
  unfold positiveMatrixRpow
  simp only [Real.rpow_zero, Real.rpow_one]
  exact ⟨cfc_one ℝ X h,cfc_id ℝ X h⟩

lemma arc (X Y : Mat I) (s : ℝ) (hp : 0 < chernoffOverlap X Y s) :
    (positiveMatrixRpow X (1-s)*positiveMatrixRpow Y s*cfc Real.log X).trace.re =
      (positiveMatrixRpow X (1-s)*positiveMatrixRpow Y s*cfc Real.log Y).trace.re ↔
      arcRelative X Y X s = arcRelative X Y Y s := by
  unfold arcRelative
  rw [Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,
      sub_right_inj]
  simp only [quantumArc,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.inv_re,Complex.ofReal_re,Complex.inv_im,Complex.ofReal_im,neg_zero,zero_div,
    zero_mul,sub_zero]
  all_goals try simp [← Complex.ofReal_inv,Complex.mul_re,hp.ne']

end Arc79
open Arc79
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1200000
theorem solution (rho sigma : Mat I)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (hir : IsUnit rho) (his : IsUnit sigma) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      deriv (chernoffOverlap rho sigma) s =
        -(positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log rho).trace.re +
         (positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log sigma).trace.re ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, chernoffOverlap rho sigma s ≤ chernoffOverlap rho sigma t) ↔
        (positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log rho).trace =
          (positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log sigma).trace) ∧
      ((positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log rho).trace =
          (positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log sigma).trace ↔
        arcRelative rho sigma rho s = arcRelative rho sigma sigma s)) ∧
    (∃ s ∈ Set.Icc (0 : ℝ) 1,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, chernoffOverlap rho sigma s ≤ chernoffOverlap rho sigma t) ∧
      arcRelative rho sigma rho s = arcRelative rho sigma sigma s) := by
  obtain ⟨U,a,hu,ha,pa⟩ := spectrumData rho hrho hir
  obtain ⟨V,b,hv,hb,pb⟩ := spectrumData sigma hsigma his
  let w := fun i : I × I => Complex.normSq ((Uᴴ*V) i.1 i.2)
  let u := fun i : I × I => a i.1
  let v := fun i : I × I => b i.2
  have hw (i : I × I) : 0 ≤ w i := Complex.normSq_nonneg _
  have eq : chernoffOverlap rho sigma = curve w u v := by
    funext s
    rw [chernoffOverlap,pa,pb,trPair,Complex.ofReal_re]
    unfold curve term
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.exp_add,← mul_assoc]
  have h0 : curve w u v 0 = 1 := by
    rw [← eq,chernoffOverlap,sub_zero,(ends rho hrho).2,(ends sigma hsigma).1,Matrix.mul_one,hrho.2]
    rfl
  have h1 : curve w u v 1 = 1 := by
    rw [← eq,chernoffOverlap,sub_self,(ends rho hrho).1,(ends sigma hsigma).2,Matrix.one_mul,hsigma.2]
    rfl
  obtain ⟨opt,c,hc,dc⟩ := optimum w u v hw (h0.trans h1.symm)
  let L := fun (s : ℝ) (g : I × I → ℝ) => ∑ i, term (w i) (u i) (v i) s * g i
  have l (s : ℝ) :
      (positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log rho).trace =
      (L s u:ℂ) := by
    rw [trace_mul_cycle,pa,pb,ha,spMul U hu,trPair]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold term w u v
    rw [Real.exp_add]
    ring
  have r (s : ℝ) :
      (positiveMatrixRpow rho (1-s)*positiveMatrixRpow sigma s*cfc Real.log sigma).trace =
      (L s v:ℂ) := by
    rw [Matrix.mul_assoc,pa,pb,hb,spMul V hv,trPair]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold term w u v
    rw [Real.exp_add]
    ring
  have sd (s : ℝ) : slope w u v s = -L s u + L s v := by
    simp only [Arc79.slope,L,mul_sub,Finset.sum_sub_distrib]
    ring
  have ar (s : ℝ) : L s u = L s v ↔ arcRelative rho sigma rho s = arcRelative rho sigma sigma s := by
    have h := arc rho sigma s (by rw [eq]; exact curve_pos w u v hw h0 s)
    rwa [l,r,Complex.ofReal_re,Complex.ofReal_re] at h
  rw [eq]
  constructor
  · intro s _
    rw [l,r,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_inj,
      (differentiates w u v s).deriv,opt,sd]
    exact ⟨rfl,by constructor <;> intro h <;> linarith,ar s⟩
  · refine ⟨c,hc,(opt c).mpr dc,(ar c).mp ?_⟩
    rw [sd] at dc
    linarith

end
