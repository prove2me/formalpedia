-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Renew46.P08.qcmiMixing
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:13:39.876706+00:00
-- url     : https://prove2.me/submissions/e3c9bb2d-5daf-47c4-a197-48583e045655

import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Theorems.hex_2e.hex_ca.Thm_WildeQIT_Compression_Supplement_theorem_11_8_1

noncomputable section

open Matrix Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Prove2Me.QcmiMixing

open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteRelativeEntropy)

private def relEntLog {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) : ℝ :=
  (trace (A * cfc Real.log A)).re - (trace (A * cfc Real.log B)).re

private def supported {I : Type} [Fintype I] (A B : Matrix I I ℂ) : Prop :=
  LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin

private theorem trace_real_smul_re {I : Type} [Fintype I] (r : ℝ) (M : Matrix I I ℂ) :
    (trace (r • M)).re = r * M.trace.re := by
  simp [Complex.real_smul, Complex.mul_re]

private theorem continuousOn_spectrum_matrix {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ M) := by
  rw [hM.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn _

private theorem cfc_log_mul_self {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (hA : A.IsHermitian) :
    A * cfc Real.log A = cfc (fun x : ℝ => x * Real.log x) A := by
  have hm := cfc_mul id Real.log A continuous_id.continuousOn
    (continuousOn_spectrum_matrix hA _)
  rw [cfc_id ℝ A hA.isSelfAdjoint] at hm
  exact hm.symm

private theorem relEntLog_smul_left {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef) (B : Matrix I I ℂ) {r : ℝ} (hr : 0 < r) :
    relEntLog (r • A) B = r * (relEntLog A B + Real.log r * A.trace.re) := by
  have hAr := hA.smul hr.le
  rw [relEntLog, cfc_log_mul_self hAr.isHermitian, ← cfc_comp_smul r
    (fun x : ℝ => x * Real.log x) A Real.continuous_mul_log.continuousOn
    hA.isHermitian.isSelfAdjoint]
  have hfun (x : ℝ) :
      (r • x) * Real.log (r • x) = r * ((x * Real.log x) + Real.log r * x) := by
    by_cases hx : x = 0
    · simp [hx]
    rw [smul_eq_mul, Real.log_mul hr.ne' hx]
    ring
  simp only [hfun]
  rw [cfc_const_mul _ _ _ (continuousOn_spectrum_matrix hA.isHermitian _),
    cfc_add _ _ _ (continuousOn_spectrum_matrix hA.isHermitian _)
      (continuousOn_spectrum_matrix hA.isHermitian _),
    cfc_const_mul _ _ _ (continuousOn_spectrum_matrix hA.isHermitian _),
    show cfc (fun x : ℝ => x) A = A from cfc_id ℝ _ hA.isHermitian.isSelfAdjoint,
    ← cfc_log_mul_self hA.isHermitian, smul_mul, trace_real_smul_re, trace_real_smul_re,
    trace_add, Complex.add_re, trace_real_smul_re, relEntLog]
  ring

private theorem qRelEntropy_eq {I : Type} [Fintype I] [d : DecidableEq I] {A B : Matrix I I ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : supported A B) :
    WildeQIT.QMemory.qRelEntropy A B = ((relEntLog A B / Real.log 2 : ℝ) : EReal) := by
  have hd : d = (fun a b : I => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hd
  let : DecidableEq I := fun a b => Classical.propDecidable (a = b)
  have hker : LinearMap.ker (Matrix.toLin' B) ≤ LinearMap.ker (Matrix.toLin' A) := by
    simpa only [Matrix.toLin'_apply', supported] using h
  have cfc_logb (X : Matrix I I ℂ) (hX : X.IsHermitian) :
      cfc (Real.logb 2) X = (Real.log 2)⁻¹ • cfc Real.log X := by
    change cfc (fun x : ℝ => Real.log x / Real.log 2) X = _
    simp_rw [div_eq_inv_mul, cfc_const_mul _ _ _ (continuousOn_spectrum_matrix hX _)]
  unfold WildeQIT.QMemory.qRelEntropy
  split
  · rw [cfc_logb A hA, cfc_logb B hB,
      Matrix.mul_smul, Matrix.mul_smul, trace_real_smul_re, trace_real_smul_re, relEntLog]
    congr 1
    rw [div_eq_inv_mul, mul_sub]
  · rename_i hn
    exact (hn hker).elim

private theorem finiteRelativeEntropy_eq_of_supported {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : supported A B) :
    finiteRelativeEntropy A B = ENNReal.ofReal (relEntLog A B + B.trace.re - A.trace.re) := by
  classical
  unfold supported at h
  simp only [finiteRelativeEntropy, h, if_true]
  rw [relEntLog, trace_sub, trace_add, trace_sub]
  simp [Complex.add_re, Complex.sub_re]

private theorem channel_trace {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (N : WildeQIT.QChannel I J) (A : Matrix I I ℂ) : (N.apply A).trace = A.trace := by
  classical
  unfold WildeQIT.QChannel.apply
  rw [trace_sum]
  calc
    ∑ i, trace (N.K i * A * (N.K i)ᴴ) = ∑ i, trace (((N.K i)ᴴ * N.K i) * A) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trace_mul_comm (N.K i * A), Matrix.mul_assoc]
    _ = A.trace := by rw [← trace_sum, ← Finset.sum_mul, N.complete, Matrix.one_mul]

private theorem channel_smul {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (N : WildeQIT.QChannel I J) (A : Matrix I I ℂ) (r : ℝ) : N.apply (r • A) = r • N.apply A := by
  simp only [WildeQIT.QChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private theorem channel_psd {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (N : WildeQIT.QChannel I J) {A : Matrix I I ℂ} (hA : A.PosSemidef) : (N.apply A).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun i _ => hA.mul_mul_conjTranspose_same (N.K i)

private theorem qRelEntropy_eq_top_of_not_supported {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : ¬ supported A B) : WildeQIT.QMemory.qRelEntropy A B = ⊤ := by
  unfold WildeQIT.QMemory.qRelEntropy
  split
  · rename_i hk
    exact (h (by simpa only [Matrix.toLin'_apply', supported] using hk)).elim
  · rfl

private theorem supported_smul_left {I : Type} [Fintype I] (A B : Matrix I I ℂ) {r : ℝ}
    (hr : r ≠ 0) : supported (r • A) B ↔ supported A B := by
  have hr' : ((r : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have mulVec_smul (x : I → ℂ) : (r • A).mulVec x = (r : ℂ) • A.mulVec x := by
    change (((r : ℂ) • A).mulVec x) = _
    exact Matrix.smul_mulVec _ _ _
  have heq : LinearMap.ker (r • A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_smul, smul_eq_zero, hr', false_or]
  simp only [supported, heq]

private theorem relEntLog_channel_of_supported {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (N : WildeQIT.QChannel I J)
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : supported A B) :
    supported (N.apply A) (N.apply B) ∧ relEntLog (N.apply A) (N.apply B) ≤ relEntLog A B := by
  let t := A.trace.re
  have ht0 : 0 ≤ t := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  have htraceIm := (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm
  obtain ht | ht := ht0.eq_or_lt
  · have hAz : A = 0 := hA.trace_eq_zero_iff.mp (Complex.ext ht.symm htraceIm)
    subst A
    simp [WildeQIT.QChannel.apply, supported, relEntLog]
  have hr : 0 < t⁻¹ := inv_pos.mpr ht
  have hR := hA.smul hr.le
  have hRho : WildeQIT.IsDensityOperator (t⁻¹ • A) := by
    refine ⟨hR, Complex.ext ?_ ?_⟩
    · rw [trace_real_smul_re, Complex.one_re]
      exact inv_mul_cancel₀ ht.ne'
    · simp [trace_smul, Complex.real_smul, Complex.mul_im, htraceIm]
  have hRAB := (supported_smul_left A B hr.ne').2 hAB
  have hd := WildeQIT.Compression.Supplement.theorem_11_8_1 (t⁻¹ • A) B hRho hB N
  rw [qRelEntropy_eq hR.isHermitian hB.isHermitian hRAB, channel_smul] at hd
  have hNAB : supported (N.apply A) (N.apply B) := by
    by_contra h
    have h' : ¬ supported (t⁻¹ • N.apply A) (N.apply B) :=
      fun h' => h ((supported_smul_left _ _ hr.ne').1 h')
    rw [qRelEntropy_eq_top_of_not_supported h'] at hd
    exact EReal.coe_ne_top _ (top_le_iff.mp hd)
  rw [qRelEntropy_eq ((channel_psd N hA).smul hr.le).isHermitian
    (channel_psd N hB).isHermitian ((supported_smul_left _ _ hr.ne').2 hNAB),
    EReal.coe_le_coe_iff, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
    relEntLog_smul_left (channel_psd N hA) _ hr, relEntLog_smul_left hA _ hr,
    channel_trace, mul_le_mul_iff_of_pos_left hr, add_le_add_iff_right] at hd
  exact ⟨hNAB, hd⟩

/-- Data processing for the generalized finite relative entropy in nats. -/
private theorem finiteRelativeEntropy_channel {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (N : WildeQIT.QChannel I J)
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy (N.apply A) (N.apply B) ≤ finiteRelativeEntropy A B := by
  classical
  by_cases hAB : supported A B
  · obtain ⟨hNAB, hd⟩ := relEntLog_channel_of_supported N hA hB hAB
    rw [finiteRelativeEntropy_eq_of_supported hNAB, finiteRelativeEntropy_eq_of_supported hAB,
      channel_trace, channel_trace]
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub_right (add_le_add_left hd _) _))
  · unfold supported at hAB
    simp only [finiteRelativeEntropy, hAB, if_false, le_top]

private theorem fromBlocks_psd {I J : Type} [Fintype I] [Fintype J]
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  have hHerm : (fromBlocks A 0 0 B).IsHermitian := by
    unfold IsHermitian
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero, hA.1.eq, hB.1.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (x ∘ Sum.inl))
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (x ∘ Sum.inr))

private def blockHom {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    Matrix I I ℂ × Matrix J J ℂ →⋆ₐ[ℂ] Matrix (I ⊕ J) (I ⊕ J) ℂ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_mul' p q := by rw [fromBlocks_multiply]; simp
  map_zero' := fromBlocks_zero
  map_add' p q := by rw [fromBlocks_add]; simp
  commutes' z := by ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one, one_apply]
  map_star' p := by simp [star_eq_conjTranspose, fromBlocks_conjTranspose]

private theorem fromBlocks_cfc {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : ℝ → ℝ) {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  classical
  let M := fromBlocks A 0 0 B
  have hM : M.IsHermitian := (fromBlocks_psd hA hB).isHermitian
  have hfA : (spectrum ℝ A).Finite := hA.1.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _
  have hfB : (spectrum ℝ B).Finite := hB.1.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _
  have hfM : (spectrum ℝ M).Finite := hM.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _
  let s := ((hfA.union hfB).union hfM).toFinset
  let p := Lagrange.interpolate s id f
  have hmatch {x : ℝ} (hx : x ∈ (spectrum ℝ A ∪ spectrum ℝ B) ∪ spectrum ℝ M) :
      f x = p.eval x := by
    symm
    exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) (by simpa [s] using hx)
  rw [show cfc f M = cfc p.eval M from cfc_congr fun _ hx => hmatch (Or.inr hx),
    show cfc f A = cfc p.eval A from cfc_congr fun _ hx => hmatch (Or.inl (Or.inl hx)),
    show cfc f B = cfc p.eval B from cfc_congr fun _ hx => hmatch (Or.inl (Or.inr hx)),
    cfc_polynomial p _ hM.isSelfAdjoint, cfc_polynomial p _ hA.1.isSelfAdjoint,
    cfc_polynomial p _ hB.1.isSelfAdjoint]
  let φ := (blockHom (I := I) (J := J)).restrictScalars ℝ
  have hφ := p.aeval_algHom_apply φ (A, B)
  rw [Polynomial.aeval_prod_apply] at hφ
  exact hφ

private theorem trace_fromBlocks {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I I ℂ) (B : Matrix I J ℂ) (C : Matrix J I ℂ) (D : Matrix J J ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem relEntLog_fromBlocks {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A B : Matrix I I ℂ} {C D : Matrix J J ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (hd : D.PosSemidef) :
    relEntLog (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) = relEntLog A B + relEntLog C D := by
  simp only [relEntLog, fromBlocks_cfc _ ha hc, fromBlocks_cfc _ hb hd, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks, Complex.add_re]
  ring

private theorem ker_le_of_posSemidef_sub {I : Type} [Fintype I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hba : (B - A).PosSemidef) :
    supported A B := by
  intro v hv
  have hvB : B *ᵥ v = 0 := hv
  have hA : 0 ≤ star v ⬝ᵥ (A *ᵥ v) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ha).2 v
  have hBA := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hba).2 v
  rw [Matrix.sub_mulVec, hvB, zero_sub, dotProduct_neg] at hBA
  exact (ha.dotProduct_mulVec_zero_iff v).1 (le_antisymm (nonpos_of_neg_nonneg hBA) hA)

private def discardBlockKraus {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] (k : Option J) :
    Matrix (I ⊕ Unit) (I ⊕ J) ℂ :=
  fun a b => match a, b, k with
    | Sum.inl i, Sum.inl j, none => if i = j then 1 else 0
    | Sum.inr _, Sum.inr j, some l => if j = l then 1 else 0
    | _, _, _ => 0

private def discardBlockChannel {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] : WildeQIT.QChannel (I ⊕ J) (I ⊕ Unit) where
  ι := Option J
  K := discardBlockKraus
  complete := by
    ext (i | i) (j | j)
    all_goals
      simp [discardBlockKraus, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_option, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, eq_comm]

private theorem discardBlockChannel_apply {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (M : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    (discardBlockChannel (I := I) (J := J)).apply M =
      fromBlocks M.toBlocks₁₁ 0 0 (fun _ _ : Unit => M.toBlocks₂₂.trace) := by
  let term (k : Option J) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℂ :=
    discardBlockKraus (I := I) k * M * (discardBlockKraus (I := I) k)ᴴ
  change (∑ k : Option J, term k) = _
  rw [Fintype.sum_option term]
  ext (i | i) (j | j)
  all_goals
    simp [term, discardBlockKraus, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
      Matrix.trace, Matrix.diag, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.fromBlocks,
      Matrix.sum_apply, eq_comm]

private def scalarMatrix (z : ℂ) : Matrix Unit Unit ℂ := fun _ _ => z

private theorem scalarMatrix_nonneg {z : ℂ} (hz : 0 ≤ z) : (scalarMatrix z).PosSemidef := by
  have h : scalarMatrix z = diagonal (fun _ : Unit => z) := by ext ⟨⟩ ⟨⟩; simp [scalarMatrix]
  rw [h]
  exact Matrix.PosSemidef.diagonal fun _ => hz

private theorem scalarMatrix_cfc (z : ℂ) (hz : z.im = 0) (f : ℝ → ℝ) :
    cfc f (scalarMatrix z) = scalarMatrix (f z.re : ℂ) := by
  have hmap (r : ℝ) : (algebraMap ℝ (Matrix Unit Unit ℂ)) r = scalarMatrix (r : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [Algebra.algebraMap_eq_smul_one, scalarMatrix, Complex.real_smul]
  have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simpa using hz.symm)
  rw [← hz', ← hmap, cfc_algebraMap, hmap]
  simp

private theorem scalarMatrix_relativeEntropy_nonneg (a b : ℂ) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a.re * (Real.log a.re - Real.log b.re) + b.re - a.re := by
  have ha0 := (Complex.nonneg_iff.mp ha).1
  have hb0 := (Complex.pos_iff.mp hb).1
  obtain h | h := ha0.eq_or_lt
  · simp [← h, hb0.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb0 h)
    rw [Real.log_div hb0.ne' h.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog ha0
    field_simp [h.ne'] at hm
    nlinarith

private def traceKraus {I : Type} [DecidableEq I] (i : I) : Matrix Unit I ℂ :=
  fun _ j => if j = i then 1 else 0

private def traceChannel {I : Type} [Fintype I] [DecidableEq I] : WildeQIT.QChannel I Unit where
  ι := I
  K := traceKraus
  complete := by
    ext i j
    simp [traceKraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

private theorem traceChannel_apply {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    (traceChannel (I := I)).apply M = scalarMatrix M.trace := by
  ext ⟨⟩ ⟨⟩
  change (∑ k : I, traceKraus k * M * (traceKraus k)ᴴ) () () = _
  simp [traceKraus, scalarMatrix, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag, eq_comm]

private theorem relEntLog_scalarMatrix (a b : ℂ) (ha : a.im = 0) (hb : b.im = 0) :
    relEntLog (scalarMatrix a) (scalarMatrix b) = a.re * (Real.log a.re - Real.log b.re) := by
  rw [relEntLog, scalarMatrix_cfc _ ha, scalarMatrix_cfc _ hb]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, scalarMatrix, Complex.mul_re]
  ring

private theorem supported_of_zero_right {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : supported A 0) : A = 0 := by
  ext i j
  have hker : (Pi.single j 1 : I → ℂ) ∈ LinearMap.ker (0 : Matrix I I ℂ).mulVecLin := by simp
  simpa [Matrix.mulVec_single] using congrFun (show A *ᵥ Pi.single j 1 = 0 from h hker) i

/-- Klein's inequality for the trace-corrected expression, derived by tracing out the matrix. -/
private theorem relEntLog_trace_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) (hab : supported A B) :
    0 ≤ relEntLog A B + B.trace.re - A.trace.re := by
  classical
  obtain h | h := hb.trace_nonneg.eq_or_lt
  · have hbz := hb.trace_eq_zero_iff.mp h.symm
    subst B
    rw [supported_of_zero_right hab]
    simp [relEntLog]
  · obtain ⟨_, hd⟩ := relEntLog_channel_of_supported traceChannel ha hb hab
    rw [traceChannel_apply, traceChannel_apply,
      relEntLog_scalarMatrix _ _ (Complex.nonneg_iff.mp ha.trace_nonneg).2.symm
        (Complex.nonneg_iff.mp hb.trace_nonneg).2.symm] at hd
    linarith [scalarMatrix_relativeEntropy_nonneg _ _ ha.trace_nonneg h]

private theorem relativeEntropy_compressBlock {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A B : Matrix (I ⊕ J) (I ⊕ J) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy A.toBlocks₁₁ B.toBlocks₁₁ ≤ finiteRelativeEntropy A B := by
  classical
  have hd := finiteRelativeEntropy_channel (discardBlockChannel (I := I) (J := J)) hA hB
  rw [discardBlockChannel_apply, discardBlockChannel_apply] at hd
  let a₀ := A.toBlocks₁₁
  let b₀ := B.toBlocks₁₁
  let a₁ := scalarMatrix A.toBlocks₂₂.trace
  let b₁ := scalarMatrix B.toBlocks₂₂.trace
  change finiteRelativeEntropy (fromBlocks a₀ 0 0 a₁) (fromBlocks b₀ 0 0 b₁) ≤ _ at hd
  have ha₀ : a₀.PosSemidef := hA.submatrix Sum.inl
  have hb₀ : b₀.PosSemidef := hB.submatrix Sum.inl
  have ha₁t : 0 ≤ A.toBlocks₂₂.trace := (hA.submatrix Sum.inr).trace_nonneg
  have hb₁t : 0 ≤ B.toBlocks₂₂.trace := (hB.submatrix Sum.inr).trace_nonneg
  have ha₁ : a₁.PosSemidef := scalarMatrix_nonneg ha₁t
  have hb₁ : b₁.PosSemidef := scalarMatrix_nonneg hb₁t
  change finiteRelativeEntropy a₀ b₀ ≤ _
  apply le_trans _ hd
  by_cases hs : supported (fromBlocks a₀ 0 0 a₁) (fromBlocks b₀ 0 0 b₁)
  · have hblock {i : Type} [Fintype i] (X : Matrix I I ℂ) (Y : Matrix i i ℂ) (x : I → ℂ) :
        fromBlocks X 0 0 Y *ᵥ Sum.elim x (0 : i → ℂ) = Sum.elim (X *ᵥ x) (0 : i → ℂ) := by
      rw [Matrix.fromBlocks_mulVec]
      ext (j | j) <;> simp
    have hs₀ : supported a₀ b₀ := by
      intro v hv
      have hv₀ : b₀ *ᵥ v = 0 := hv
      have hv₁ : fromBlocks b₀ 0 0 b₁ *ᵥ Sum.elim v (0 : Unit → ℂ) = 0 := by
        rw [hblock, hv₀]
        ext (j | j) <;> rfl
      have hv₂ : fromBlocks a₀ 0 0 a₁ *ᵥ Sum.elim v (0 : Unit → ℂ) = 0 := hs hv₁
      rw [hblock] at hv₂
      exact funext fun i => congrFun hv₂ (Sum.inl i)
    have hs₁ : supported a₁ b₁ := by
      intro v hv
      have hv₀ : b₁ *ᵥ v = 0 := hv
      have hv₁ : fromBlocks b₀ 0 0 b₁ *ᵥ Sum.elim (0 : I → ℂ) v = 0 := by
        rw [Matrix.fromBlocks_mulVec]
        ext (j | j) <;> simp [hv₀]
      have hv₂ : fromBlocks a₀ 0 0 a₁ *ᵥ Sum.elim (0 : I → ℂ) v = 0 := hs hv₁
      rw [Matrix.fromBlocks_mulVec] at hv₂
      ext ⟨⟩
      simpa using congrFun hv₂ (Sum.inr ())
    have hnonneg : 0 ≤ relEntLog a₁ b₁ + b₁.trace.re - a₁.trace.re := by
      obtain he | hb := hb₁t.eq_or_lt
      · have hb₁z : b₁ = 0 := by ext ⟨⟩ ⟨⟩; exact he.symm
        have ha₁z : a₁ = 0 := by
          ext ⟨⟩ ⟨⟩
          have hv : (fun _ : Unit => (1 : ℂ)) ∈ LinearMap.ker b₁.mulVecLin := by simp [hb₁z]
          have hz := congrFun (show a₁ *ᵥ (fun _ : Unit => (1 : ℂ)) = 0 from hs₁ hv) ()
          simpa [Matrix.mulVec, dotProduct] using hz
        simp [ha₁z, hb₁z, relEntLog]
      · dsimp [a₁, b₁]
        rw [relEntLog, scalarMatrix_cfc _ ((Complex.nonneg_iff.mp ha₁t).2.symm),
          scalarMatrix_cfc _ ((Complex.nonneg_iff.mp hb₁t).2.symm)]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, scalarMatrix, Fintype.sum_unique,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hsc := scalarMatrix_relativeEntropy_nonneg _ _ ha₁t hb
        simp only [Matrix.trace, Matrix.diag] at hsc
        linarith
    rw [finiteRelativeEntropy_eq_of_supported hs₀, finiteRelativeEntropy_eq_of_supported hs,
      relEntLog_fromBlocks ha₀ hb₀ ha₁ hb₁, trace_fromBlocks, trace_fromBlocks,
      Complex.add_re, Complex.add_re]
    apply ENNReal.ofReal_le_ofReal
    linarith
  · unfold supported at hs
    simp [finiteRelativeEntropy, hs]

private def reindexHom {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Matrix I I ℂ →⋆ₐ[ℂ] Matrix J J ℂ where
  __ := Matrix.reindexAlgEquiv ℂ ℂ e |>.toAlgHom
  map_star' M := by
    change reindex e e (star M) = star (reindex e e M)
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_reindex]

private theorem reindex_trace {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Matrix I I ℂ) : (reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

private theorem reindex_cfc {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (f : ℝ → ℝ) {A : Matrix I I ℂ} (ha : A.IsHermitian) :
    reindex e e (cfc f A) = cfc f (reindex e e A) := by
  let φ := reindexHom e
  have hφ : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hHerm : IsSelfAdjoint (φ A) := by rw [IsSelfAdjoint, ← map_star, ha.isSelfAdjoint.star_eq]
  exact φ.map_cfc f A (continuousOn_spectrum_matrix ha _) hφ ha.isSelfAdjoint hHerm

private theorem reindex_supported {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) {A B : Matrix I I ℂ} : supported (reindex e e A) (reindex e e B) ↔ supported A B := by
  have aux {U V : Type} [Fintype U] [Fintype V] (f : U ≃ V) {M N : Matrix U U ℂ}
      (h : supported M N) : supported (reindex f f M) (reindex f f N) := by
    intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_reindex, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at hv ⊢
    exact h hv
  refine ⟨fun h => ?_, aux e⟩
  have he (M : Matrix I I ℂ) : reindex e.symm e.symm (reindex e e M) = M := by
    ext i j
    change M (e.symm (e i)) (e.symm (e j)) = M i j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simpa only [he] using aux e.symm h

private theorem finiteRelativeEntropy_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) {A B : Matrix I I ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    finiteRelativeEntropy (reindex e e A) (reindex e e B) = finiteRelativeEntropy A B := by
  classical
  by_cases h : supported A B
  · rw [finiteRelativeEntropy_eq_of_supported ((reindex_supported e).2 h),
      finiteRelativeEntropy_eq_of_supported h, relEntLog, relEntLog,
      ← reindex_cfc e Real.log ha.1, ← reindex_cfc e Real.log hb.1]
    change ENNReal.ofReal ((trace (reindexHom e A * reindexHom e (cfc Real.log A))).re -
      (trace (reindexHom e A * reindexHom e (cfc Real.log B))).re +
      (reindex e e B).trace.re - (reindex e e A).trace.re) = _
    rw [← map_mul, ← map_mul]
    simp only [show ∀ M, reindexHom e M = reindex e e M from fun _ => rfl, reindex_trace]
  · have h' : ¬ supported (reindex e e A) (reindex e e B) := fun he => h ((reindex_supported e).1 he)
    unfold supported at h h'
    simp only [finiteRelativeEntropy, h, h', if_false]

private theorem finiteRelativeEntropy_submatrix {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : I ↪ J) {A B : Matrix J J ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    finiteRelativeEntropy (A.submatrix f f) (B.submatrix f f) ≤ finiteRelativeEntropy A B := by
  classical
  let e : (I ⊕ {j : J // j ∉ Set.range f}) ≃ J :=
    ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have hleft (i : I) : e (Sum.inl i) = f i := rfl
  have hd := relativeEntropy_compressBlock (hA := ha.submatrix e) (hB := hb.submatrix e)
  change finiteRelativeEntropy ((A.submatrix e e).toBlocks₁₁) ((B.submatrix e e).toBlocks₁₁) ≤
    finiteRelativeEntropy (reindex e.symm e.symm A) (reindex e.symm e.symm B) at hd
  rw [finiteRelativeEntropy_reindex e.symm ha hb] at hd
  have hEq (M : Matrix J J ℂ) : (M.submatrix e e).toBlocks₁₁ = M.submatrix f f := by
    ext i j
    exact congrArg₂ M (hleft i) (hleft j)
  simpa only [hEq] using hd

private theorem trace_mul_re_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt A
  have hs : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hh : (S * B * Sᴴ).PosSemidef := hb.mul_mul_conjTranspose_same S
  have he : (S * B * Sᴴ).trace = (A * B).trace := by
    rw [trace_mul_cycle, hs.1.eq, CFC.sqrt_mul_sqrt_self A ha.nonneg]
  exact he ▸ (Complex.nonneg_iff.mp hh.trace_nonneg).1

private theorem cfc_log_add_scalar {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (ha : A.IsHermitian) (t : ℝ) :
    cfc Real.log (A + t • 1) = cfc (fun x : ℝ => Real.log (x + t)) A := by
  change cfc Real.log (A + t • 1) = cfc (fun x : ℝ => Real.log (id x + t)) A
  rw [cfc_comp' Real.log (fun x : ℝ => id x + t) A
    ((Matrix.finite_real_spectrum (A := A)).image _ |>.continuousOn _)
    (continuousOn_id.add continuousOn_const) ha.isSelfAdjoint,
    cfc_add_const t id A continuous_id.continuousOn ha.isSelfAdjoint,
    cfc_id ℝ A ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

private theorem trace_mul_cfc_formula {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {B : Matrix I I ℂ} (hb : B.IsHermitian) (f : ℝ → ℝ) :
    (trace (A * cfc f B)).re = ∑ i,
      (((hb.eigenvectorUnitary : Matrix I I ℂ)ᴴ * A *
        (hb.eigenvectorUnitary : Matrix I I ℂ)) i i).re * f (hb.eigenvalues i) := by
  rw [hb.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    ← Matrix.mul_assoc A, trace_mul_cycle, ← Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_def, Complex.mul_re]

private theorem tendency_trace_mul_log_add_scalar {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hb : B.PosSemidef) (hab : supported A B) :
    Tendsto (fun t : ℝ => (trace (A * cfc Real.log (B + t • 1))).re)
      (𝓝 0) (𝓝 ((trace (A * cfc Real.log B)).re)) := by
  simp_rw [cfc_log_add_scalar hb.1, trace_mul_cfc_formula A hb.1]
  let U : Matrix I I ℂ := hb.1.eigenvectorUnitary
  apply tendsto_finsetSum
  intro i _
  by_cases hi : hb.1.eigenvalues i = 0
  · have hmul : B * U = U * diagonal (fun i : I => (hb.1.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hb.1.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, star_eq_conjTranspose]
      simp only [U, ← star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.mul_one]
      rfl
    have hcol : B *ᵥ (fun j => U j i) = 0 := by
      ext j
      have h := congrFun (congrFun hmul j) i
      rw [Matrix.mul_diagonal] at h
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hi] using h
    have hAcol : A *ᵥ (fun j => U j i) = 0 := hab hcol
    have hzero : (Uᴴ * A * U) i i = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      have h := congrFun hAcol j
      change (∑ k, A j k * U k i) = 0 at h
      rw [Matrix.mul_apply, h, mul_zero]
    change Tendsto (fun t => ((Uᴴ * A * U) i i).re * Real.log (hb.1.eigenvalues i + t)) _
      (𝓝 (((Uᴴ * A * U) i i).re * Real.log (hb.1.eigenvalues i)))
    simp [hzero]
  · have ht : ContinuousAt (fun t : ℝ => hb.1.eigenvalues i + t) 0 := by fun_prop
    simpa using tendsto_const_nhds.mul (ht.log (by simpa using hi)).tendsto

/-- A larger reference decreases the logarithmic part of relative entropy on the
support of the input. The small positive scalar regularization is removed by
`tendency_trace_mul_log_add_scalar`, including for singular references. -/
private theorem trace_mul_log_re_mono {I : Type} [Fintype I] [DecidableEq I]
    {X A B : Matrix I I ℂ} (hx : X.PosSemidef) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (hab : A ≤ B) (hxa : supported X A) :
    (trace (X * cfc Real.log A)).re ≤ (trace (X * cfc Real.log B)).re := by
  have hxb : supported X B := le_trans (ker_le_of_posSemidef_sub ha (Matrix.le_iff.mp hab)) hxa
  have hl := (tendency_trace_mul_log_add_scalar ha hxa).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hr := (tendency_trace_mul_log_add_scalar hb hxb).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have ht' : 0 < t := ht
  have hd : (A + t • 1).PosDef := by
    rw [add_comm]
    exact (Matrix.PosDef.one.smul ht').add_posSemidef ha
  have hlog : cfc Real.log (A + t • 1) ≤ cfc Real.log (B + t • 1) :=
    CFC.log_le_log (add_le_add_left hab _) hd.isStrictlyPositive
  have hnonneg := trace_mul_re_nonneg hx (Matrix.le_iff.mp hlog)
  rwa [Matrix.mul_sub, trace_sub, Complex.sub_re, sub_nonneg] at hnonneg

private theorem trace_mul_log_smul_add {I : Type} [Fintype I] [DecidableEq I]
    {X A : Matrix I I ℂ} (ha : A.PosSemidef) (hxa : supported X A) {r : ℝ} (hr : 0 < r) :
    (trace (X * cfc Real.log (r • A))).re =
      (trace (X * cfc Real.log A)).re + Real.log r * X.trace.re := by
  rw [← cfc_comp_smul r Real.log A (Matrix.finite_real_spectrum (A := A) |>.image _ |>.continuousOn _)
    ha.1.isSelfAdjoint]
  rw [trace_mul_cfc_formula X ha.1, trace_mul_cfc_formula X ha.1]
  let U : Matrix I I ℂ := ha.1.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have htrace : (Uᴴ * X * U).trace = X.trace := by rw [trace_mul_cycle, hU, Matrix.one_mul]
  have hdiagSum : ∑ i, ((Uᴴ * X * U) i i).re = X.trace.re := by
    rw [← Complex.re_sum]
    exact congrArg Complex.re htrace
  change (∑ i, ((Uᴴ * X * U) i i).re * Real.log (r * ha.1.eigenvalues i)) =
    (∑ i, ((Uᴴ * X * U) i i).re * Real.log (ha.1.eigenvalues i)) + _
  rw [← hdiagSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ha.1.eigenvalues i = 0
  · have hmul : A * U = U * diagonal (fun i : I => (ha.1.eigenvalues i : ℂ)) := by
      conv_lhs => rw [ha.1.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
        star_eq_conjTranspose]
      simp only [U, ← star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.mul_one]
      rfl
    have hcol : A *ᵥ (fun j => U j i) = 0 := by
      ext j
      have h := congrFun (congrFun hmul j) i
      rw [Matrix.mul_diagonal] at h
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hi] using h
    have hXcol : X *ᵥ (fun j => U j i) = 0 := hxa hcol
    have hzero : (Uᴴ * X * U) i i = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      have h := congrFun hXcol j
      change (∑ k, X j k * U k i) = 0 at h
      rw [Matrix.mul_apply, h, mul_zero]
    simp [hzero]
  · rw [Real.log_mul hr.ne' hi]
    ring

private theorem relEntLog_le_of_scaled_le {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) {r : ℝ}
    (hr : 0 < r) (hab : r • A ≤ B) : relEntLog A B ≤ -Real.log r * A.trace.re := by
  have hsup : supported A (r • A) := by
    have he : supported (r • A) A := (supported_smul_left A A hr.ne').2 le_rfl
    have hf : LinearMap.ker (r • A).mulVecLin = LinearMap.ker A.mulVecLin := by
      apply le_antisymm _ he
      intro x hx
      have hx' : (r : ℂ) • A.mulVec x = 0 := by
        rw [← Matrix.smul_mulVec]
        exact hx
      change A *ᵥ x = 0
      exact (smul_eq_zero.mp hx').resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
    exact hf.le
  have hmono := trace_mul_log_re_mono ha (ha.smul hr.le) hb hab hsup
  rw [trace_mul_log_smul_add ha le_rfl hr] at hmono
  unfold relEntLog
  linarith

private theorem supported_of_scaled_le {I : Type} [Fintype I] {A B : Matrix I I ℂ}
    (ha : A.PosSemidef) {r : ℝ} (hr : 0 < r) (hab : (B - r • A).PosSemidef) : supported A B :=
  (supported_smul_left A B hr.ne').1 (ker_le_of_posSemidef_sub (ha.smul hr.le) hab)

private theorem relEntLog_smul_of_supported {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) (hab : supported A B)
    {r : ℝ} (hr : 0 < r) : relEntLog (r • A) (r • B) = r * relEntLog A B := by
  have hh := trace_mul_log_smul_add hb hab hr
  rw [relEntLog_smul_left ha _ hr]
  suffices relEntLog A (r • B) = relEntLog A B - Real.log r * A.trace.re by rw [this]; ring
  unfold relEntLog
  rw [hh]
  ring

private theorem supported_smul_both {I : Type} [Fintype I] {A B : Matrix I I ℂ}
    (hab : supported A B) {r : ℝ} (hr : r ≠ 0) : supported (r • A) (r • B) := by
  have hmul (M : Matrix I I ℂ) : (r • M).mulVecLin = (r : ℂ) • M.mulVecLin := by
    ext x i
    exact congrFun (Matrix.smul_mulVec (r : ℂ) M x) i
  intro x hx
  rw [LinearMap.mem_ker, hmul, LinearMap.smul_apply, smul_eq_zero,
    (show ((r : ℂ) = 0) = False from eq_false (Complex.ofReal_ne_zero.mpr hr)), false_or] at hx ⊢
  exact hab hx

/-- Passing a mixture through a channel can only decrease the gap between the
entropy of its average and the average of its entropies. -/
private theorem relEntLog_ensemble_channel {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (N : WildeQIT.QChannel I J)
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    relEntLog (N.apply A) ((N.apply A) + (N.apply B)) +
      relEntLog (N.apply B) ((N.apply A) + (N.apply B)) ≤
    relEntLog A (A + B) + relEntLog B (A + B) := by
  have ha' : supported A (A + B) := ker_le_of_posSemidef_sub ha (by simpa using hb)
  have hb' : supported B (A + B) := ker_le_of_posSemidef_sub hb (by simpa [add_comm] using ha)
  have hN : N.apply (A + B) = N.apply A + N.apply B := by
    simp [WildeQIT.QChannel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hma := (relEntLog_channel_of_supported N ha (ha.add hb) ha').2
  have hmb := (relEntLog_channel_of_supported N hb (ha.add hb) hb').2
  rw [hN] at hma hmb
  exact add_le_add hma hmb

private def mixGap {I : Type} [Fintype I] [DecidableEq I]
    (p : ℝ) (A B : Matrix I I ℂ) : ℝ :=
  let M := p • A + (1 - p) • B
  p * relEntLog A M + (1 - p) * relEntLog B M

private theorem mixGap_bounds {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ mixGap p A B ∧ mixGap p A B ≤
      -(p * Real.log p) * A.trace.re - ((1 - p) * Real.log (1 - p)) * B.trace.re := by
  let q := 1 - p
  let M := p • A + q • B
  have hq : 0 < q := sub_pos.mpr hp1
  have hm : M.PosSemidef := (ha.smul hp.le).add (hb.smul hq.le)
  have hA : p • A ≤ M := le_add_of_nonneg_right (hb.smul hq.le).nonneg
  have hB : q • B ≤ M := le_add_of_nonneg_left (ha.smul hp.le).nonneg
  constructor
  · have hA' := relEntLog_trace_nonneg ha hm (supported_of_scaled_le ha hp (Matrix.le_iff.mp hA))
    have hB' := relEntLog_trace_nonneg hb hm (supported_of_scaled_le hb hq (Matrix.le_iff.mp hB))
    have hsum := add_nonneg (mul_nonneg hp.le hA') (mul_nonneg hq.le hB')
    have htr : M.trace.re = p * A.trace.re + q * B.trace.re := by
      simp only [M, trace_add, Complex.add_re, trace_real_smul_re]
    rw [htr] at hsum
    change 0 ≤ p * relEntLog A M + q * relEntLog B M
    dsimp only [q] at hsum ⊢
    linear_combination hsum
  · have h1 := relEntLog_le_of_scaled_le ha hm hp hA
    have h2 := relEntLog_le_of_scaled_le hb hm hq hB
    have h := add_le_add (mul_le_mul_of_nonneg_left h1 hp.le) (mul_le_mul_of_nonneg_left h2 hq.le)
    change p * relEntLog A M + q * relEntLog B M ≤ _
    calc
      p * relEntLog A M + q * relEntLog B M ≤
          p * (-Real.log p * A.trace.re) + q * (-Real.log q * B.trace.re) := h
      _ = _ := by dsimp [q]; ring

private theorem channel_add {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (N : WildeQIT.QChannel I J) (A B : Matrix I I ℂ) : N.apply (A + B) = N.apply A + N.apply B := by
  simp [WildeQIT.QChannel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private theorem mixGap_channel {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (N : WildeQIT.QChannel I J) {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) : mixGap p (N.apply A) (N.apply B) ≤ mixGap p A B := by
  let q := 1 - p
  let M := p • A + q • B
  have hq : 0 < q := sub_pos.mpr hp1
  have hm : M.PosSemidef := (ha.smul hp.le).add (hb.smul hq.le)
  have hA : p • A ≤ M := le_add_of_nonneg_right (hb.smul hq.le).nonneg
  have hB : q • B ≤ M := le_add_of_nonneg_left (ha.smul hp.le).nonneg
  have e : N.apply M = p • N.apply A + q • N.apply B := by rw [channel_add, channel_smul, channel_smul]
  have hdA := (relEntLog_channel_of_supported N ha hm
    (supported_of_scaled_le ha hp (Matrix.le_iff.mp hA))).2
  have hdB := (relEntLog_channel_of_supported N hb hm
    (supported_of_scaled_le hb hq (Matrix.le_iff.mp hB))).2
  rw [e] at hdA hdB
  exact add_le_add (mul_le_mul_of_nonneg_left hdA hp.le) (mul_le_mul_of_nonneg_left hdB hq.le)

private def traceLog {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) : ℝ :=
  (A * cfc Real.log A).trace.re

private theorem mixGap_eq {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) (A B : Matrix I I ℂ) :
    mixGap p A B = p * traceLog A + (1 - p) * traceLog B - traceLog (p • A + (1 - p) • B) := by
  simp only [mixGap, relEntLog, traceLog, Matrix.add_mul, Matrix.smul_mul,
    trace_add, Complex.add_re, trace_real_smul_re]
  ring

open scoped Kronecker

private def traceLeftKraus {I J : Type} [DecidableEq I] [DecidableEq J] (i : I) : Matrix J (I × J) ℂ :=
  fun a b => if b = (i, a) then 1 else 0

private def traceLeftChannel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    WildeQIT.QChannel (I × J) J where
  ι := I
  K := traceLeftKraus
  complete := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [traceLeftKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.one_apply, Prod.ext_iff, eq_comm]
    have hterm (c : I) (x : J) :
        (if k = c ∧ l = x then if i = c ∧ j = x then (1 : ℂ) else 0 else 0) =
          if i = k ∧ j = l then if c = k then if x = l then 1 else 0 else 0 else 0 := by
      split_ifs <;> simp_all
    simp_rw [hterm]
    split <;> simp_all

private def trL {I J : Type} [Fintype I] (A : Matrix (I × J) (I × J) ℂ) : Matrix J J ℂ :=
  fun j l => ∑ i, A (i, j) (i, l)

private def trR {I J : Type} [Fintype J] (A : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  fun i k => ∑ j, A (i, j) (k, j)

private theorem traceLeftChannel_apply {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : Matrix (I × J) (I × J) ℂ) :
    (traceLeftChannel (I := I) (J := J)).apply A = trL A := by
  ext i j
  change (∑ k : I, traceLeftKraus (J := J) k * A * (traceLeftKraus (J := J) k)ᴴ) i j = _
  simp only [Matrix.sum_apply, trL, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [traceLeftKraus, Matrix.conjTranspose_apply, ite_mul, mul_ite]

private def traceRightKraus {I J : Type} [DecidableEq I] [DecidableEq J] (j : J) : Matrix I (I × J) ℂ :=
  fun a b => if b = (a, j) then 1 else 0

private def traceRightChannel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    WildeQIT.QChannel (I × J) I where
  ι := J
  K := traceRightKraus
  complete := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [traceRightKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.one_apply, Prod.ext_iff, eq_comm]
    have hterm (c : J) (x : I) :
        (if k = x ∧ l = c then if i = x ∧ j = c then (1 : ℂ) else 0 else 0) =
          if i = k ∧ j = l then if c = l then if x = k then 1 else 0 else 0 else 0 := by
      split_ifs <;> simp_all
    simp_rw [hterm]
    split <;> simp_all

private theorem traceRightChannel_apply {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : Matrix (I × J) (I × J) ℂ) :
    (traceRightChannel (I := I) (J := J)).apply A = trR A := by
  ext i j
  change (∑ k : J, traceRightKraus (I := I) k * A * (traceRightKraus (I := I) k)ᴴ) i j = _
  simp only [Matrix.sum_apply, trR, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [traceRightKraus, Matrix.conjTranspose_apply, ite_mul, mul_ite]

private theorem trL_psd {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix (I × J) (I × J) ℂ} (hA : A.PosSemidef) : (trL A).PosSemidef := by
  rw [← traceLeftChannel_apply]
  exact channel_psd _ hA

private theorem trR_psd {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix (I × J) (I × J) ℂ} (hA : A.PosSemidef) : (trR A).PosSemidef := by
  rw [← traceRightChannel_apply]
  exact channel_psd _ hA

private theorem trL_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix (I × J) (I × J) ℂ) : (trL A).trace = A.trace := by
  rw [← traceLeftChannel_apply, channel_trace]

private theorem trR_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix (I × J) (I × J) ℂ) : (trR A).trace = A.trace := by
  rw [← traceRightChannel_apply, channel_trace]

private theorem trR_matrix_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix (I × J) (I × J) ℂ) (C : Matrix I I ℂ) :
    (A * (C ⊗ₖ (1 : Matrix J J ℂ))).trace = (trR A * C).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, trR, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem trL_matrix_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix (I × J) (I × J) ℂ) (D : Matrix J J ℂ) :
    (A * ((1 : Matrix I I ℂ) ⊗ₖ D)).trace = (trL A * D).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, mul_ite, mul_zero, zero_mul, one_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, trL,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

private theorem cfc_diagonal_real {I : Type} [Fintype I] [DecidableEq I] (d : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (f (d i) : ℂ)) := by
  let D : Matrix I I ℂ := diagonal (fun i => (d i : ℂ))
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp)
  classical
  let s := (Matrix.finite_real_spectrum (A := D)).toFinset ∪ Finset.univ.image d
  let p := Lagrange.interpolate s id f
  have hp (x : ℝ) (hx : x ∈ s) : f x = p.eval x :=
    (Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) hx).symm
  have hD' : cfc f D = cfc p.eval D := cfc_congr fun x hx => hp x (Finset.mem_union_left _ (by simpa using hx))
  change cfc f D = _
  rw [hD', cfc_polynomial _ _ hD.isSelfAdjoint]
  have hdiag : p.aeval D = diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) := by
    let φ : (I → ℂ) →ₐ[ℝ] Matrix I I ℂ := (Matrix.diagonalAlgHom (n := I) ℂ).restrictScalars ℝ
    have h := p.aeval_algHom_apply φ (fun i => (d i : ℂ))
    rw [Polynomial.aeval_pi_apply] at h
    have h' : p.aeval D = diagonal (fun i => p.aeval ((d i : ℝ) : ℂ)) := h
    rw [h']
    congr 1
    funext i
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (d i) p
  rw [hdiag]
  congr 1
  funext i
  rw [hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ _)))]

private theorem supported_trL_factor {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix (I × J) (I × J) ℂ} (ha : A.PosSemidef) :
    supported A ((1 : Matrix I I ℂ) ⊗ₖ trL A) := by
  intro v hv
  have hmul : ((1 : Matrix I I ℂ) ⊗ₖ trL A) *ᵥ v = 0 := hv
  have hrow (i : I) : trL A *ᵥ (fun j => v (i, j)) = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, ite_mul, zero_mul] using congrFun hmul (i, j)
  let w (k : I) (u : J → ℂ) : I × J → ℂ := fun x => if x.1 = k then u x.2 else 0
  have hform (x : J → ℂ) : star x ⬝ᵥ (trL A *ᵥ x) =
      ∑ k : I, star (w k x) ⬝ᵥ (A *ᵥ w k x) := by
    have hr (k : I) (j : J) : (A *ᵥ w k x) (k, j) = ∑ l : J, A (k, j) (k, l) * x l := by
      simp [Matrix.mulVec, dotProduct, w, Fintype.sum_prod_type, mul_ite, eq_comm]
    have hrowForm (k : I) : star (w k x) ⬝ᵥ (A *ᵥ w k x) =
        ∑ j : J, star (x j) * (∑ l : J, A (k, j) (k, l) * x l) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      have haux (i : I) (j : J) : star (w k x (i, j)) * (A *ᵥ w k x) (i, j) =
          if i = k then star (x j) * (A *ᵥ w k x) (k, j) else 0 := by
        by_cases h : i = k
        · subst i; simp [w]
        · simp [w, h]
      simp_rw [haux, hr]
      simp [Finset.sum_ite_irrel]
    simp_rw [hrowForm]
    simp only [Matrix.mulVec, dotProduct, trL, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ j : J, ∑ l : J, ∑ k : I, star (x j) * (A (k, j) (k, l) * x l)) =
          ∑ j : J, ∑ k : I, ∑ l : J, star (x j) * (A (k, j) (k, l) * x l) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hz (i k : I) : A *ᵥ w k (fun j => v (i, j)) = 0 := by
    let x : J → ℂ := fun j => v (i, j)
    have hzero : (∑ l : I, star (w l x) ⬝ᵥ (A *ᵥ w l x)) = 0 := by
      rw [← hform, hrow i, dotProduct_zero]
    have hNonneg (l : I) : 0 ≤ star (w l x) ⬝ᵥ (A *ᵥ w l x) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp ha).2 _
    have hRealSum : (∑ l : I, (star (w l x) ⬝ᵥ (A *ᵥ w l x)).re) = 0 := by
      simpa [Complex.re_sum] using congrArg Complex.re hzero
    have hRe0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => (Complex.nonneg_iff.mp (hNonneg l)).1)).mp hRealSum k (Finset.mem_univ k)
    exact (ha.dotProduct_mulVec_zero_iff _).1
      (Complex.ext hRe0 (Complex.nonneg_iff.mp (hNonneg k)).2.symm)
  have hvSum : v = ∑ k : I, w k (fun j => v (k, j)) := by
    ext ⟨i, j⟩
    simp [w, eq_comm]
  change A *ᵥ v = 0
  rw [hvSum, ← Matrix.mulVecLin_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ => hz k k

private theorem supported_trR_factor {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix (I × J) (I × J) ℂ} (ha : A.PosSemidef) :
    supported A ((trR A) ⊗ₖ (1 : Matrix J J ℂ)) := by
  let e := Equiv.prodComm I J
  have h := supported_trL_factor (ha.submatrix e.symm)
  apply (reindex_supported e).1
  have he : reindex e e ((trR A) ⊗ₖ (1 : Matrix J J ℂ)) =
      (1 : Matrix J J ℂ) ⊗ₖ trL (A.submatrix e.symm e.symm) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [e, trR, trL, mul_comm]
  rw [he]
  exact h

private theorem supported_product_factors {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix (I × J) (I × J) ℂ}
    {C : Matrix I I ℂ} {D : Matrix J J ℂ} (hc : C.PosSemidef) (hd : D.PosSemidef)
    (hAC : supported A (C ⊗ₖ (1 : Matrix J J ℂ)))
    (hAD : supported A ((1 : Matrix I I ℂ) ⊗ₖ D)) : supported A (C ⊗ₖ D) := by
  let U : Matrix I I ℂ := hc.1.eigenvectorUnitary
  let V : Matrix J J ℂ := hd.1.eigenvectorUnitary
  let W := U ⊗ₖ V
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU' : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hV' : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hwu : Wᴴ * W = 1 := by
    dsimp [W]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]
  have hwu' : W * Wᴴ = 1 := by
    dsimp [W]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU', hV', one_kronecker_one]
  let l (i : I) := (hc.1.eigenvalues i : ℂ)
  let m (j : J) := (hd.1.eigenvalues j : ℂ)
  have hcEq : C = U * diagonal l * Uᴴ := hc.1.spectral_theorem.trans (by
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]; rfl)
  have hdEq : D = V * diagonal m * Vᴴ := hd.1.spectral_theorem.trans (by
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]; rfl)
  have hprod : C ⊗ₖ D = W * diagonal (fun k => l k.1 * m k.2) * Wᴴ := by
    rw [hcEq, hdEq, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      ← conjTranspose_kronecker]
  have hleft : C ⊗ₖ (1 : Matrix J J ℂ) = W * diagonal (fun k => l k.1) * Wᴴ := by
    have hv : (1 : Matrix J J ℂ) = V * (1 : Matrix J J ℂ) * Vᴴ := by
      rw [Matrix.mul_one, ← star_eq_conjTranspose]
      exact (Unitary.coe_mul_star_self hd.1.eigenvectorUnitary).symm
    nth_rw 1 [hcEq, hv]
    rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker, ← diagonal_one,
      diagonal_kronecker_diagonal]
    simp [W]
  have hright : (1 : Matrix I I ℂ) ⊗ₖ D = W * diagonal (fun k => m k.2) * Wᴴ := by
    have hu : (1 : Matrix I I ℂ) = U * (1 : Matrix I I ℂ) * Uᴴ := by
      rw [Matrix.mul_one, ← star_eq_conjTranspose]
      exact (Unitary.coe_mul_star_self hc.1.eigenvectorUnitary).symm
    nth_rw 1 [hdEq, hu]
    rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker, ← diagonal_one,
      diagonal_kronecker_diagonal]
    simp [W]
  intro v hv
  let z := Wᴴ *ᵥ v
  have hvz : W *ᵥ z = v := by
    change W *ᵥ (Wᴴ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hwu', Matrix.one_mulVec]
  have hv0 : (C ⊗ₖ D) *ᵥ v = 0 := hv
  rw [hprod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv0
  have hz : diagonal (fun k => l k.1 * m k.2) *ᵥ z = 0 := by
    have h := congrArg (fun y => Wᴴ *ᵥ y) hv0
    rwa [Matrix.mulVec_mulVec, hwu, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  let z1 (i : I × J) := if l i.1 = 0 then z i else 0
  let z2 (i : I × J) := if l i.1 = 0 then 0 else z i
  have h12 : z1 + z2 = z := by ext i; by_cases he : l i.1 = 0 <;> simp [z1, z2, he]
  have hz1 : diagonal (fun k : I × J => l k.1) *ᵥ z1 = 0 := by
    ext i
    by_cases he : l i.1 = 0 <;> simp [Matrix.mulVec_diagonal, z1, he]
  have hz2 : diagonal (fun k : I × J => m k.2) *ᵥ z2 = 0 := by
    ext i
    by_cases he : l i.1 = 0
    · simp [Matrix.mulVec_diagonal, z2, he]
    have h := congrFun hz i
    simpa [Matrix.mulVec_diagonal, z2, he, mul_assoc] using h
  have hv1 : (C ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ (W *ᵥ z1) = 0 := by
    rw [hleft, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec z1 Wᴴ W,
      hwu, Matrix.one_mulVec, hz1, Matrix.mulVec_zero]
  have hv2 : ((1 : Matrix I I ℂ) ⊗ₖ D) *ᵥ (W *ᵥ z2) = 0 := by
    rw [hright, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec z2 Wᴴ W,
      hwu, Matrix.one_mulVec, hz2, Matrix.mulVec_zero]
  have hs1 : A *ᵥ (W *ᵥ z1) = 0 := hAC hv1
  have hs2 : A *ᵥ (W *ᵥ z2) = 0 := hAD hv2
  change A *ᵥ v = 0
  rw [← hvz, ← h12, Matrix.mulVec_add, Matrix.mulVec_add, hs1, hs2, add_zero]

private theorem conjugate_cfc {I : Type} [Fintype I] [DecidableEq I]
    (U : unitary (Matrix I I ℂ)) (f : ℝ → ℝ) {A : Matrix I I ℂ} (ha : A.IsHermitian) :
    cfc f ((U : Matrix I I ℂ) * A * (U : Matrix I I ℂ)ᴴ) =
      (U : Matrix I I ℂ) * cfc f A * (U : Matrix I I ℂ)ᴴ := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have hcont : Continuous φ := φ.toAlgEquiv.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hHerm : IsSelfAdjoint (φ A) := by rw [IsSelfAdjoint, ← map_star, ha.isSelfAdjoint.star_eq]
  have h := (φ.toStarAlgHom.map_cfc f A (continuousOn_spectrum_matrix ha _) hcont
    ha.isSelfAdjoint hHerm).symm
  change cfc f (φ A) = φ (cfc f A) at h
  simpa only [φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using h

private theorem trace_log_product {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix (I × J) (I × J) ℂ}
    {C : Matrix I I ℂ} {D : Matrix J J ℂ} (hc : C.PosSemidef) (hd : D.PosSemidef)
    (hAD : supported A (C ⊗ₖ D)) :
    (A * cfc Real.log (C ⊗ₖ D)).trace.re =
      (trR A * cfc Real.log C).trace.re + (trL A * cfc Real.log D).trace.re := by
  let U : Matrix I I ℂ := hc.1.eigenvectorUnitary
  let V : Matrix J J ℂ := hd.1.eigenvectorUnitary
  let W := U ⊗ₖ V
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU' : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hV' : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hwu : Wᴴ * W = 1 := by
    dsimp [W]; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]
  have hwu' : W * Wᴴ = 1 := by
    dsimp [W]; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU', hV', one_kronecker_one]
  let Uw : unitary (Matrix (I × J) (I × J) ℂ) := ⟨W, by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨hwu, hwu'⟩⟩
  let l (i : I) := hc.1.eigenvalues i
  let m (j : J) := hd.1.eigenvalues j
  have hC : C = U * diagonal (fun i => (l i : ℂ)) * Uᴴ := hc.1.spectral_theorem.trans (by
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]; rfl)
  have hD : D = V * diagonal (fun i => (m i : ℂ)) * Vᴴ := hd.1.spectral_theorem.trans (by
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]; rfl)
  have hlogC : cfc Real.log C = U * diagonal (fun i => (Real.log (l i) : ℂ)) * Uᴴ := by
    rw [hc.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]; rfl
  have hlogD : cfc Real.log D = V * diagonal (fun i => (Real.log (m i) : ℂ)) * Vᴴ := by
    rw [hd.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]; rfl
  let dc (k : I × J) := l k.1
  let dd (k : I × J) := m k.2
  have hprod : C ⊗ₖ D = W * diagonal (fun k => ((dc k * dd k : ℝ) : ℂ)) * Wᴴ := by
    rw [hC, hD, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      ← conjTranspose_kronecker]
    simp only [W, dc, dd, Complex.ofReal_mul]
  have hprodHerm : (diagonal (fun k => ((dc k * dd k : ℝ) : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp)
  have hprodlog : cfc Real.log (C ⊗ₖ D) =
      W * diagonal (fun k => ((Real.log (dc k * dd k) : ℝ) : ℂ)) * Wᴴ := by
    rw [hprod, show ∀ X : Matrix (I × J) (I × J) ℂ, W * X * Wᴴ =
      (Uw : Matrix (I × J) (I × J) ℂ) * X * (Uw : Matrix (I × J) (I × J) ℂ)ᴴ from fun _ => rfl,
      conjugate_cfc Uw _ hprodHerm, cfc_diagonal_real]
  have hlogL : (cfc Real.log C) ⊗ₖ (1 : Matrix J J ℂ) =
      W * diagonal (fun k => (Real.log (dc k) : ℂ)) * Wᴴ := by
    calc
      _ = (U * diagonal (fun i => (Real.log (l i) : ℂ)) * Uᴴ) ⊗ₖ (V * 1 * Vᴴ) := by
        rw [hlogC, Matrix.mul_one, hV']
      _ = _ := by
        rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker, ← diagonal_one,
          diagonal_kronecker_diagonal]
        simp [W, dc]
  have hlogR : (1 : Matrix I I ℂ) ⊗ₖ (cfc Real.log D) =
      W * diagonal (fun k => (Real.log (dd k) : ℂ)) * Wᴴ := by
    calc
      _ = (U * 1 * Uᴴ) ⊗ₖ (V * diagonal (fun i => (Real.log (m i) : ℂ)) * Vᴴ) := by
        rw [hlogD, Matrix.mul_one, hU']
      _ = _ := by
        rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker, ← diagonal_one,
          diagonal_kronecker_diagonal]
        simp [W, dd]
  have hdiag (f : I × J → ℝ) :
      (A * (W * diagonal (fun k => (f k : ℂ)) * Wᴴ)).trace.re =
        ∑ k, ((Wᴴ * A * W) k k).re * f k := by
    rw [← Matrix.mul_assoc A, trace_mul_cycle, ← Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.mul_re]
  rw [← trR_matrix_trace, ← trL_matrix_trace, hprodlog, hlogL, hlogR,
    hdiag, hdiag, hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hzero : dc k * dd k = 0
  · let w : I × J → ℂ := fun i => W i k
    have hWcol : (C ⊗ₖ D) *ᵥ w = 0 := by
      have hw : (C ⊗ₖ D) * W = W * diagonal (fun k => ((dc k * dd k : ℝ) : ℂ)) := by
        rw [hprod, Matrix.mul_assoc, hwu, Matrix.mul_one]
      ext i
      have h := congrFun (congrFun hw i) k
      rw [Matrix.mul_diagonal] at h
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, hzero] using h
    have hAcol : A *ᵥ w = 0 := hAD hWcol
    have hdiag0 : (Wᴴ * A * W) k k = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := congrFun hAcol i
      change (∑ j, A i j * W j k) = 0 at hi
      rw [Matrix.mul_apply, hi, mul_zero]
    simp [hdiag0]
  · rw [Real.log_mul (fun he => hzero (by simp [he])) (fun he => hzero (by simp [he]))]
    ring

private def trM {I J K : Type} [Fintype J] (A : Matrix (I × (J × K)) (I × (J × K)) ℂ) :
    Matrix (I × K) (I × K) ℂ := fun i j => ∑ k : J, A (i.1, (k, i.2)) (j.1, (k, j.2))

private def midEquiv (I J K : Type) : I × (J × K) ≃ J × (I × K) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem trM_eq {I J K : Type} [Fintype J] (A : Matrix (I × (J × K)) (I × (J × K)) ℂ) :
    trM A = trL (reindex (midEquiv I J K) (midEquiv I J K) A) := rfl

private theorem trL_trM {I J K : Type} [Fintype I] [Fintype J]
    (A : Matrix (I × (J × K)) (I × (J × K)) ℂ) : trL (trM A) = trL (trL A) := by
  ext i j
  change (∑ a : I, ∑ b : J, A (a, (b, i)) (a, (b, j))) = ∑ b : J, ∑ a : I, A (a, (b, i)) (a, (b, j))
  exact Finset.sum_comm

private theorem traceLog_reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    traceLog (reindex e e A) = traceLog A := by
  unfold traceLog
  rw [← reindex_cfc e Real.log ha.1]
  change (trace (reindexHom e A * reindexHom e (cfc Real.log A))).re = _
  rw [← map_mul]
  exact congrArg Complex.re (reindex_trace e (A * cfc Real.log A))

private def finiteCmi {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix (I × (J × K)) (I × (J × K)) ℂ) : ℝ :=
  traceLog A - traceLog (trM A) - traceLog (trL A) + traceLog (trL (trL A))

private theorem trL_mix {I J : Type} [Fintype I]
    (A B : Matrix (I × J) (I × J) ℂ) (p : ℝ) :
    trL (p • A + (1 - p) • B) = p • trL A + (1 - p) • trL B := by
  ext i j
  simp [trL, Finset.sum_add_distrib, Finset.smul_sum]

private theorem trM_mix {I J K : Type} [Fintype J]
    (A B : Matrix (I × (J × K)) (I × (J × K)) ℂ) (p : ℝ) :
    trM (p • A + (1 - p) • B) = p • trM A + (1 - p) • trM B := by
  ext i j
  simp [trM, Finset.sum_add_distrib, Finset.smul_sum]

private theorem finiteCmi_mixing {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {A B : Matrix (I × (J × K)) (I × (J × K)) ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    p * finiteCmi A + (1 - p) * finiteCmi B ≤ finiteCmi (p • A + (1 - p) • B) +
      -(p * Real.log p) * A.trace.re - ((1 - p) * Real.log (1 - p)) * B.trace.re := by
  have hFull := (mixGap_bounds ha hb p hp hp1).2
  have hAC := (mixGap_bounds (show (trM A).PosSemidef from by
      rw [trM_eq]; exact trL_psd (ha.submatrix (midEquiv I J K).symm))
    (show (trM B).PosSemidef from by rw [trM_eq]; exact trL_psd (hb.submatrix (midEquiv I J K).symm)) p hp hp1).1
  have hBC := mixGap_channel (traceLeftChannel (I := J) (J := K)) (trL_psd ha) (trL_psd hb)
    p hp hp1
  rw [traceLeftChannel_apply, traceLeftChannel_apply] at hBC
  simp only [mixGap_eq] at hFull hAC hBC
  unfold finiteCmi
  rw [trL_mix, trM_mix, trL_mix]
  linear_combination hFull + hAC + hBC

private def coordCut {I : Type} (s : Finset I) (A : Matrix I I ℂ) : Matrix s s ℂ :=
  A.submatrix Subtype.val Subtype.val

attribute [local instance] Classical.decEq

private def coordEntropy {I : Type} (s : Finset I) (A B : Matrix I I ℂ) : ℝ≥0∞ :=
  finiteRelativeEntropy (coordCut s A) (coordCut s B)

private theorem coordEntropy_le {I : Type} {s t : Finset I} (hst : s ⊆ t)
    {A B : Matrix I I ℂ} (ha : (coordCut t A).PosSemidef) (hb : (coordCut t B).PosSemidef) :
    coordEntropy s A B ≤ coordEntropy t A B := by
  classical
  let f : s ↪ t := ⟨fun x => ⟨x.val, hst x.prop⟩, fun _ _ h => Subtype.ext (congrArg (fun y : t => (y : I)) h)⟩
  have hcut (M : Matrix I I ℂ) : (coordCut t M).submatrix f f = coordCut s M := rfl
  simpa only [coordEntropy, hcut] using finiteRelativeEntropy_submatrix f ha hb

private theorem tendsto_coordEntropy {I : Type} {A B : Matrix I I ℂ}
    (ha : ∀ s : Finset I, (coordCut s A).PosSemidef)
    (hb : ∀ s : Finset I, (coordCut s B).PosSemidef) :
    Tendsto (fun s : Finset I => coordEntropy s A B) atTop
      (𝓝 (QAlgorithms.Papers.Independent.Frontier18.P07.extendedRelativeEntropyNats A B)) := by
  have hm : Monotone (fun s => coordEntropy s A B) :=
    fun _ t hst => coordEntropy_le hst (ha t) (hb t)
  convert tendsto_atTop_iSup hm using 2
  unfold QAlgorithms.Papers.Independent.Frontier18.P07.extendedRelativeEntropyNats
  congr 1

private theorem norm_sum_sq_le {I : Type} [Fintype I] (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖z i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) (fun i => ‖z i‖)

private theorem quadratic_conjTranspose_mul {I J : Type} [Fintype I] [Fintype J]
    (Z : Matrix I J ℂ) (v : J → ℂ) :
    (star v ⬝ᵥ ((Zᴴ * Z) *ᵥ v)).re = ∑ k, ‖(Z *ᵥ v) k‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    dotProduct, Complex.re_sum]
  congr 1
  funext k
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private def rowVector {I J : Type} [DecidableEq I] (i : I) (v : I × J → ℂ) : I × J → ℂ :=
  fun x => if x.1 = i then v x else 0

private theorem sum_rowVector {I J : Type} [Fintype I] [DecidableEq I] (v : I × J → ℂ) :
    (∑ i, rowVector i v) = v := by
  ext ⟨i, j⟩
  simp [rowVector]

private theorem rowVec_quadratic {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (X : Matrix (I × J) (I × J) ℂ) (i : I) (v : I × J → ℂ) :
    star (rowVector i v) ⬝ᵥ (X *ᵥ rowVector i v) =
      star (fun j => v (i, j)) ⬝ᵥ ((X.submatrix (Prod.mk i) (Prod.mk i)) *ᵥ fun j => v (i, j)) := by
  have h (a : I) (j : J) : (X *ᵥ rowVector i v) (a, j) =
      ∑ l : J, X (a, j) (i, l) * v (i, l) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rowVector, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  have he (a : I) (j : J) : star (rowVector i v (a, j)) * (X *ᵥ rowVector i v) (a, j) =
      if a = i then star (v (i, j)) * (∑ l : J, X (i, j) (i, l) * v (i, l)) else 0 := by
    by_cases hEq : a = i
    · subst a; simp [rowVector, h]
    · simp [rowVector, hEq]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp [Matrix.mulVec, dotProduct]

private theorem one_kronecker_quadratic {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (D : Matrix J J ℂ) (v : I × J → ℂ) :
    star v ⬝ᵥ (((1 : Matrix I I ℂ) ⊗ₖ D) *ᵥ v) =
      ∑ i : I, star (fun j => v (i, j)) ⬝ᵥ (D *ᵥ fun j => v (i, j)) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, Pi.star_apply, Finset.sum_ite_irrel, eq_comm]

private theorem le_card_smul_reference {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    X ≤ (Fintype.card I : ℝ) • ((1 : Matrix I I ℂ) ⊗ₖ trL X) := by
  have href := (Matrix.PosSemidef.one (n := I) (R := ℂ)).kronecker (trL_psd hX)
  obtain ⟨Z, hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have hZ' : X = Zᴴ * Z := by simpa only [Matrix.star_eq_conjTranspose] using hZ
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((href.smul (by positivity)).1.sub hX.1) fun v => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  apply Complex.le_def.mpr
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_kronecker_quadratic,
      Complex.re_sum]
    calc
      (star v ⬝ᵥ (X *ᵥ v)).re = ∑ k, ‖(∑ i, Z *ᵥ rowVector i v) k‖ ^ 2 := by
        rw [hZ', quadratic_conjTranspose_mul, ← Matrix.mulVec_sum, sum_rowVector]
      _ ≤ (Fintype.card I : ℝ) * ∑ i, (star (rowVector i v) ⬝ᵥ (X *ᵥ rowVector i v)).re := by
        simp only [hZ', quadratic_conjTranspose_mul, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (i : I) (k : I × J) =>
          (Fintype.card I : ℝ) * ‖(Z *ᵥ rowVector i v) k‖ ^ 2)]
        exact Finset.sum_le_sum fun k _ => by
          rw [← Finset.mul_sum]
          exact norm_sum_sq_le (fun i => (Z *ᵥ rowVector i v) k)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun i _ => ?_
        rw [rowVec_quadratic]
        have hs : trL X = ∑ a : I, X.submatrix (Prod.mk a) (Prod.mk a) := by
          ext j k; simp [trL, Matrix.sum_apply]
        rw [hs, Matrix.sum_mulVec]
        rw [show star (fun j => v (i, j)) ⬝ᵥ (∑ a, X.submatrix (Prod.mk a) (Prod.mk a) *ᵥ fun j => v (i, j)) =
            ∑ a, star (fun j => v (i, j)) ⬝ᵥ (X.submatrix (Prod.mk a) (Prod.mk a) *ᵥ fun j => v (i, j)) by
          simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_comm]
        rw [Complex.re_sum]
        exact Finset.single_le_sum (fun a _ => (Complex.nonneg_iff.mp
          ((hX.submatrix (Prod.mk a)).dotProduct_mulVec_nonneg (fun j => v (i, j)))).1) (Finset.mem_univ i)
  · exact (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).2.symm.trans
      (Complex.nonneg_iff.mp ((href.smul (show (0 : ℝ) ≤ Fintype.card I by positivity)).dotProduct_mulVec_nonneg v)).2

open QAlgorithms.Papers.Independent.Frontier18.P08
  (PositiveCoefficients partialTraceFirst partialTraceSecond operatorTrace)
open QAlgorithms.Papers.Independent.Frontier18.P07 (extendedRelativeEntropyNats)
open QAlgorithms.Papers.Independent.Dependency50.P33 (productCoeff)
open QAlgorithms.Papers.Independent.Renew46.P08 (qmi homogeneousQmi countableMarginalAC)

private theorem posSemidef_of_finite_forms {I : Type} {X : Matrix I I ℂ}
    (hX : PositiveCoefficients X) : X.PosSemidef := by
  classical
  have hcut (s : Finset I) (v : s → ℂ) :
      0 ≤ star v ⬝ᵥ (coordCut s X *ᵥ v) := by
    let V : I → ℂ := fun i => if hi : i ∈ s then v ⟨i, hi⟩ else 0
    have hform : star v ⬝ᵥ (coordCut s X *ᵥ v) =
        ∑ i ∈ s, ∑ j ∈ s, star (V i) * X i j * V j := by
      rw [← Finset.sum_attach s]
      simp only [dotProduct, Matrix.mulVec, coordCut, Matrix.submatrix_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_attach s]
      simp [V, mul_assoc]
    rw [hform]
    exact Complex.nonneg_iff.mpr ⟨(hX s V).2, (hX s V).1.symm⟩
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    have him (k : I) : (X k k).im = 0 := by
      simpa using (hX {k} (fun _ => 1)).1
    by_cases hij : i = j
    · subst j
      exact Complex.ext (by simp) (by simp [Complex.star_def, him])
    · have ha := (hX {i, j} (fun _ => 1)).1
      have hb := (hX {i, j} (fun k => if k = i then 1 else Complex.I)).1
      simp [Finset.sum_insert, hij, Ne.symm hij, Complex.star_def, Complex.add_im, him] at ha
      simp [Finset.sum_insert, hij, Ne.symm hij, Complex.star_def, Complex.mul_im,
        Complex.mul_re, Complex.add_im, him] at hb
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re]; linarith
      · simp only [Complex.star_def, Complex.conj_im]; linarith
  · intro x
    let v : x.support → ℂ := fun i => x i
    have hform : star v ⬝ᵥ (coordCut x.support X *ᵥ v) =
        x.sum (fun i xi => x.sum (fun j xj => star xi * X i j * xj)) := by
      unfold Finsupp.sum
      rw [← Finset.sum_attach x.support]
      simp only [dotProduct, Matrix.mulVec, coordCut, Matrix.submatrix_apply, Pi.star_apply, v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_attach x.support]
      simp only [mul_assoc, Finset.attach_eq_univ]
    exact hform ▸ hcut x.support v

private theorem norm_entry_le_diag_sum {I : Type} {X : Matrix I I ℂ}
    (hX : X.PosSemidef) (i j : I) : ‖X i j‖ ≤ (X i i).re + (X j j).re := by
  let f : Bool → I := fun b => if b then j else i
  let A := X.submatrix f f
  have hA := hX.submatrix f
  obtain ⟨Z, hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hentry (a b : Bool) : X (f a) (f b) = ∑ k, star (Z k a) * Z k b := by
    change A a b = _
    change A = _ at hZ
    rw [hZ]
    simp only [Matrix.star_apply, Matrix.mul_apply]
  have hdiag (a : Bool) : (X (f a) (f a)).re = ∑ k, ‖Z k a‖ ^ 2 := by
    rw [hentry, Complex.re_sum]
    congr 1
    funext k
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h := calc
    ‖X (f false) (f true)‖ ≤ ∑ k, ‖star (Z k false) * Z k true‖ := by
      rw [hentry]; exact norm_sum_le _ _
    _ ≤ (X (f false) (f false)).re + (X (f true) (f true)).re := by
      rw [hdiag, hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖Z k false‖ - ‖Z k true‖)]
  simpa [f] using h

private theorem summable_sliced_norm {I L : Type} {X : Matrix I I ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re)
    (f g : L ↪ I) : Summable (fun a => ‖X (f a) (g a)‖) := by
  apply ((ht.comp_injective f.injective).add (ht.comp_injective g.injective)).of_nonneg_of_le
  · intro a; positivity
  · exact fun a => norm_entry_le_diag_sum hX (f a) (g a)

private theorem summable_sliced {I L : Type} {X : Matrix I I ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re)
    (f g : L ↪ I) : Summable (fun a => X (f a) (g a)) :=
  (summable_sliced_norm hX ht f g).of_norm

private def keepRight {I J : Type} (s : Finset J) (X : Matrix (I × J) (I × J) ℂ) :
    Matrix (I × s) (I × s) ℂ := X.submatrix (fun i => (i.1, i.2.val)) (fun i => (i.1, i.2.val))

private theorem partialTraceSecond_hasSum {I J : Type} {X : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) (i j : I) :
    HasSum (fun a : J => X (i, a) (j, a)) (partialTraceSecond X i j) :=
  (summable_sliced hX ht ⟨Prod.mk i, Prod.mk_right_injective i⟩
    ⟨Prod.mk j, Prod.mk_right_injective j⟩).hasSum

private theorem tendsto_rectangle {I J : Type} [Fintype I] :
    Tendsto (fun s : Finset J => (Finset.univ : Finset I) ×ˢ s) atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  classical
  filter_upwards [eventually_ge_atTop (t.image Prod.snd)] with s hs
  intro x hx
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hs (Finset.mem_image_of_mem _ hx)⟩

private def rectangleEquiv {I J : Type} [Fintype I] (s : Finset J) :
    I × s ≃ ↥((Finset.univ : Finset I) ×ˢ s) where
  toFun x := ⟨(x.1, x.2), Finset.mem_product.mpr ⟨Finset.mem_univ _, x.2.prop⟩⟩
  invFun x := (x.val.1, ⟨x.val.2, (Finset.mem_product.mp x.prop).2⟩)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

set_option maxHeartbeats 1500000 in
private theorem tendsto_rectEntropy {I J : Type} [Fintype I] [DecidableEq I]
    {X Y : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    Tendsto (fun s : Finset J => finiteRelativeEntropy (keepRight s X) (keepRight s Y)) atTop
      (𝓝 (extendedRelativeEntropyNats X Y)) := by
  have h := (tendsto_coordEntropy (fun _ => hX.submatrix _) (fun _ => hY.submatrix _)).comp
    (tendsto_rectangle (I := I))
  refine h.congr fun s => ?_
  have hxs : (keepRight s X).PosSemidef := hX.submatrix _
  have hys : (keepRight s Y).PosSemidef := hY.submatrix _
  have hxr : reindex (rectangleEquiv s) (rectangleEquiv s) (keepRight s X) =
      coordCut (Finset.univ ×ˢ s) X := rfl
  have hyr : reindex (rectangleEquiv s) (rectangleEquiv s) (keepRight s Y) =
      coordCut (Finset.univ ×ˢ s) Y := rfl
  dsimp only [Function.comp_apply, coordEntropy]
  rw [← hxr, ← hyr]
  letI : DecidableEq (I × J) := Classical.decEq (I × J)
  convert finiteRelativeEntropy_reindex (rectangleEquiv s) hxs hys using 1

private theorem continuous_trace_re {I : Type} [Fintype I] :
    Continuous (fun X : Matrix I I ℂ => X.trace.re) :=
  Complex.continuous_re.comp (Matrix.traceLinearMap I ℂ ℂ).continuous_of_finiteDimensional

private theorem tendsto_matrix_of_entries {I J L : Type} [Fintype I] [Fintype J]
    {f : L → Matrix I J ℂ} {l : Filter L} {M : Matrix I J ℂ}
    (h : ∀ i j, Tendsto (fun k => f k i j) l (𝓝 (M i j))) : Tendsto f l (𝓝 M) := by
  classical
  have hsum (A : Matrix I J ℂ) : ∑ i : I, ∑ j : J, A i j • Matrix.single i j (1 : ℂ) = A := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and, smul_ite]
  have hm (i : I) (j : J) := (h i j).smul_const (Matrix.single i j (1 : ℂ))
  have hl := tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset J) fun j _ => hm i j
  simpa only [hsum] using hl

private theorem tendsto_keepRight_leftMarginal {I J : Type} [Fintype I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun i => (X i i).re) :
    Tendsto (fun s : Finset J => trR (keepRight s X)) atTop (𝓝 (partialTraceSecond X)) := by
  apply tendsto_matrix_of_entries
  intro i j
  have h : Tendsto (fun s : Finset J => ∑ a ∈ s, X (i, a) (j, a)) atTop
      (𝓝 (partialTraceSecond X i j)) := partialTraceSecond_hasSum hX ht i j
  have he (s : Finset J) : trR (keepRight s X) i j = ∑ a ∈ s, X (i, a) (j, a) :=
    Finset.sum_coe_sort s (fun a => X (i, a) (j, a))
  simpa only [he] using h

private theorem keepRight_leftMarginal_mono {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    Monotone fun s : Finset J => trR (keepRight s X) := by
  classical
  let f (j : J) : Matrix I I ℂ := X.submatrix (fun i => (i,j)) (fun i => (i,j))
  have hs (s : Finset J) : trR (keepRight s X) = ∑ j ∈ s, f j := by
    ext a b
    simpa [trR, keepRight, f, Matrix.sum_apply] using Finset.sum_coe_sort s (fun j => X (a,j) (b,j))
  intro s t hst
  change trR (keepRight s X) ≤ trR (keepRight t X)
  rw [hs, hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg hst fun j _ _ => (hX.submatrix _).nonneg

private theorem keepRight_leftMarginal_le {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re)
    (s : Finset J) : trR (keepRight s X) ≤ partialTraceSecond X := by
  apply ge_of_tendsto (tendsto_keepRight_leftMarginal hX ht)
  filter_upwards [eventually_ge_atTop s] with t hst
  exact keepRight_leftMarginal_mono hX hst

private theorem trace_partialTraceSecond_re {I J : Type} [Fintype I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    (partialTraceSecond X).trace.re = operatorTrace X := by
  rw [operatorTrace, ht.tsum_prod, tsum_fintype, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := (partialTraceSecond_hasSum hX ht i i).map Complex.reCLM Complex.continuous_re
  exact h.tsum_eq.symm

private theorem trace_keepRight_le {I J : Type} [Fintype I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re)
    (s : Finset J) : (keepRight s X).trace.re ≤ operatorTrace X := by
  rw [operatorTrace]
  have htrace : (keepRight s X).trace.re = ∑ x ∈ (Finset.univ : Finset I) ×ˢ s, (X x x).re := by
    classical
    rw [← Finset.sum_coe_sort]
    simp only [Matrix.trace, Complex.re_sum]
    exact Fintype.sum_equiv (rectangleEquiv s) _ _ fun _ => rfl
  rw [htrace]
  exact ht.sum_le_tsum _ fun i _ => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1

private def realRelativeEntropy {I : Type} [Fintype I] [DecidableEq I] (X Y : Matrix I I ℂ) : ℝ :=
  relEntLog X Y + Y.trace.re - X.trace.re

private theorem finiteRelativeEntropy_eq_ofReal_relative {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hXY : supported X Y) :
    finiteRelativeEntropy X Y = ENNReal.ofReal (realRelativeEntropy X Y) :=
  finiteRelativeEntropy_eq_of_supported hXY

private theorem realRelativeEntropy_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (hXY : supported X Y) :
    0 ≤ realRelativeEntropy X Y := relEntLog_trace_nonneg hX hY hXY

private theorem referenceBound {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    [DecidableEq I] [DecidableEq J] {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    realRelativeEntropy X ((1 : Matrix I I ℂ) ⊗ₖ trL X) ≤
      (Real.log (Fintype.card I) + Fintype.card I - 1) * X.trace.re := by
  let d : ℝ := Fintype.card I
  have hd : 0 < d := by dsimp [d]; positivity
  have hle : d⁻¹ • X ≤ (1 : Matrix I I ℂ) ⊗ₖ trL X := by
    have h := smul_le_smul_of_nonneg_left (le_card_smul_reference hX) (inv_nonneg.mpr hd.le)
    rwa [smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at h
  have hp := (Matrix.PosSemidef.one (n := I) (R := ℂ)).kronecker (trL_psd hX)
  have hb := relEntLog_le_of_scaled_le hX hp (inv_pos.mpr hd) hle
  rw [Real.log_inv, neg_neg] at hb
  unfold realRelativeEntropy
  rw [Matrix.trace_kronecker, Matrix.trace_one, trL_trace]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  dsimp [d] at hb
  linarith

private theorem posSemidef_of_rectangles {I J : Type} [Fintype I]
    {X : Matrix (I × J) (I × J) ℂ} (h : ∀ s : Finset J, (keepRight s X).PosSemidef) :
    X.PosSemidef := by
  apply posSemidef_of_finite_forms
  intro t z
  classical
  let s := t.image Prod.snd
  let e (x : t) : I × s := (x.val.1, ⟨x.val.2, Finset.mem_image_of_mem _ x.prop⟩)
  have hp : (coordCut t X).PosSemidef := (h s).submatrix e
  have hform := hp.dotProduct_mulVec_nonneg (fun x => z x.val)
  have he : star (fun x : t => z x.val) ⬝ᵥ (coordCut t X *ᵥ fun x => z x.val) =
      ∑ i ∈ t, ∑ j ∈ t, star (z i) * X i j * z j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, coordCut, Matrix.submatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_coe_sort t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort t]
    simp only [mul_assoc]
  rw [he] at hform
  exact ⟨(Complex.nonneg_iff.mp hform).2.symm, (Complex.nonneg_iff.mp hform).1⟩

private theorem keepRight_partialTraceFirst {I J : Type} [Fintype I] (s : Finset J)
    (X : Matrix (I × J) (I × J) ℂ) : coordCut s (partialTraceFirst X) = trL (keepRight s X) := by
  ext i j
  simp [coordCut, partialTraceFirst, trL, tsum_fintype, keepRight]

private theorem keepRight_product {I J : Type} (s : Finset J)
    (C : Matrix I I ℂ) (D : Matrix J J ℂ) :
    keepRight s (productCoeff C D) = C ⊗ₖ coordCut s D := rfl

private theorem posSemidef_leftMarginal {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    (partialTraceSecond X).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply ge_of_tendsto (tendsto_keepRight_leftMarginal hX ht)
  exact Filter.Eventually.of_forall fun s => (trR_psd (hX.submatrix _)).nonneg

private theorem posSemidef_product_leftMarginal {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} {C : Matrix I I ℂ} (hX : X.PosSemidef) (hC : C.PosSemidef) :
    (productCoeff C (partialTraceFirst X)).PosSemidef := by
  apply posSemidef_of_rectangles
  intro s
  rw [keepRight_product, keepRight_partialTraceFirst]
  exact hC.kronecker (trL_psd (hX.submatrix _))

private theorem tendsto_referenceReal {I J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    extendedRelativeEntropyNats X (productCoeff (1 : Matrix I I ℂ) (partialTraceFirst X)) ≠ ⊤ ∧
    Tendsto (fun s : Finset J => realRelativeEntropy (keepRight s X)
      ((1 : Matrix I I ℂ) ⊗ₖ trL (keepRight s X))) atTop
      (𝓝 (extendedRelativeEntropyNats X (productCoeff (1 : Matrix I I ℂ) (partialTraceFirst X))).toReal) := by
  let R := productCoeff (1 : Matrix I I ℂ) (partialTraceFirst X)
  have hlim := tendsto_rectEntropy hX (posSemidef_product_leftMarginal hX Matrix.PosSemidef.one)
  have hd : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hf : 0 ≤ Real.log (Fintype.card I) + Fintype.card I - 1 := by
    linarith [Real.log_nonneg hd]
  have hb : extendedRelativeEntropyNats X R ≤ ENNReal.ofReal
      ((Real.log (Fintype.card I) + Fintype.card I - 1) * operatorTrace X) := by
    apply le_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro s
    have hcut : (keepRight s X).PosSemidef := hX.submatrix _
    rw [keepRight_product, keepRight_partialTraceFirst,
      finiteRelativeEntropy_eq_ofReal_relative (supported_trL_factor hcut)]
    apply ENNReal.ofReal_le_ofReal
    exact (referenceBound hcut).trans (mul_le_mul_of_nonneg_left (trace_keepRight_le hX ht s) hf)
  have hfin : extendedRelativeEntropyNats X R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨hfin, ?_⟩
  apply ((ENNReal.continuousAt_toReal hfin).tendsto.comp hlim).congr
  intro s
  have h : (keepRight s X).PosSemidef := hX.submatrix _
  have hp := (Matrix.PosSemidef.one (n := I) (R := ℂ)).kronecker (trL_psd h)
  have hs := supported_trL_factor h
  dsimp only [Function.comp_apply]
  rw [keepRight_product, keepRight_partialTraceFirst, finiteRelativeEntropy_eq_ofReal_relative hs,
    ENNReal.toReal_ofReal (realRelativeEntropy_nonneg h hp hs)]

private theorem tendsto_trace_keepRight {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    Tendsto (fun s : Finset J => (keepRight s X).trace.re) atTop (𝓝 (operatorTrace X)) := by
  have h := continuous_trace_re.continuousAt.tendsto.comp (tendsto_keepRight_leftMarginal hX ht)
  rw [trace_partialTraceSecond_re hX ht] at h
  exact h.congr fun s => congrArg Complex.re (trR_trace (keepRight s X))

private theorem referenceSupport {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {X : Matrix (I × J) (I × J) ℂ} {C : Matrix I I ℂ} {r : ℝ}
    (hX : X.PosSemidef) (hC : C.PosSemidef) (hr : 0 < r) (hCr : r • trR X ≤ C) :
    supported X (C ⊗ₖ trL X) := by
  apply supported_product_factors hC (trL_psd hX) _ (supported_trL_factor hX)
  have hp := (Matrix.le_iff.mp hCr).kronecker (Matrix.PosSemidef.one (n := J) (R := ℂ))
  have he : (C - r • trR X) ⊗ₖ (1 : Matrix J J ℂ) =
      C ⊗ₖ (1 : Matrix J J ℂ) - r • (trR X ⊗ₖ (1 : Matrix J J ℂ)) := by
    rw [← Matrix.smul_kronecker]
    ext ⟨i,j⟩ ⟨k,l⟩
    exact sub_mul _ _ _
  rw [he] at hp
  exact (supported_of_scaled_le ((trR_psd hX).kronecker Matrix.PosSemidef.one) hr hp).trans
    (supported_trR_factor hX)

private theorem relativeIdentityReference {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    realRelativeEntropy X ((1 : Matrix I I ℂ) ⊗ₖ trL X) =
      traceLog X - traceLog (trL X) + (Fintype.card I - (1 : ℝ)) * X.trace.re := by
  unfold realRelativeEntropy relEntLog
  rw [trace_log_product Matrix.PosSemidef.one (trL_psd hX) (supported_trL_factor hX),
    show cfc Real.log (1 : Matrix I I ℂ) = 0 from CFC.log_one, Matrix.mul_zero, trace_zero,
    Complex.zero_re, zero_add, Matrix.trace_kronecker, Matrix.trace_one, trL_trace]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, traceLog]
  ring

private theorem relativeProductReference {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X : Matrix (I × J) (I × J) ℂ} {C : Matrix I I ℂ}
    (hX : X.PosSemidef) (hC : C.PosSemidef) (hs : supported X (C ⊗ₖ trL X)) :
    realRelativeEntropy X (C ⊗ₖ trL X) =
      realRelativeEntropy X ((1 : Matrix I I ℂ) ⊗ₖ trL X) - (trR X * cfc Real.log C).trace.re +
        (C.trace.re - Fintype.card I) * X.trace.re := by
  rw [relativeIdentityReference hX]
  unfold realRelativeEntropy relEntLog
  rw [trace_log_product hC (trL_psd hX) hs, Matrix.trace_kronecker, trL_trace]
  -- Expand the trace of the product of the two marginal traces.
  simp only [Complex.mul_re, (Complex.nonneg_iff.mp hC.trace_nonneg).2.symm, zero_mul, sub_zero, traceLog]
  ring

private theorem tendsto_relativeProductReference {I J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} {C : Matrix I I ℂ} (hX : X.PosSemidef)
    (ht : Summable fun i => (X i i).re) (hC : C.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hCr : r • partialTraceSecond X ≤ C) :
    (extendedRelativeEntropyNats X (productCoeff C (partialTraceFirst X))) ≠ ⊤ ∧
    (extendedRelativeEntropyNats X (productCoeff C (partialTraceFirst X))).toReal =
      (extendedRelativeEntropyNats X (productCoeff (1 : Matrix I I ℂ) (partialTraceFirst X))).toReal -
        (partialTraceSecond X * cfc Real.log C).trace.re +
        (C.trace.re - Fintype.card I) * operatorTrace X := by
  let D := partialTraceFirst X
  let k := (extendedRelativeEntropyNats X (productCoeff (1 : Matrix I I ℂ) D)).toReal -
      (partialTraceSecond X * cfc Real.log C).trace.re +
      (C.trace.re - Fintype.card I) * operatorTrace X
  have hcut (s : Finset J) : (keepRight s X).PosSemidef := hX.submatrix _
  have hs (s : Finset J) : supported (keepRight s X) (C ⊗ₖ trL (keepRight s X)) :=
    referenceSupport (hcut s) hC hr
      ((smul_le_smul_of_nonneg_left (keepRight_leftMarginal_le hX ht s) hr.le).trans hCr)
  have hcrossfun : Continuous (fun M : Matrix I I ℂ => (M * cfc Real.log C).trace.re) :=
    continuous_trace_re.comp (continuous_id.mul continuous_const)
  have hcross := hcrossfun.continuousAt.tendsto.comp (tendsto_keepRight_leftMarginal hX ht)
  have hl : Tendsto (fun s : Finset J => realRelativeEntropy (keepRight s X)
      (C ⊗ₖ trL (keepRight s X))) atTop (𝓝 k) := by
    refine (((tendsto_referenceReal hX ht).2.sub hcross).add ((tendsto_trace_keepRight hX ht).const_mul _)).congr fun s => ?_
    exact (relativeProductReference (hcut s) hC (hs s)).symm
  have hpos : 0 ≤ k := ge_of_tendsto hl (Filter.Eventually.of_forall fun s =>
    realRelativeEntropy_nonneg (hcut s) (hC.kronecker (trL_psd (hcut s))) (hs s))
  have hl' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl
  have he := tendsto_nhds_unique (tendsto_rectEntropy hX (posSemidef_product_leftMarginal hX hC))
    (hl'.congr fun s => by
      dsimp only [Function.comp_apply]
      rw [keepRight_product, keepRight_partialTraceFirst, finiteRelativeEntropy_eq_ofReal_relative (hs s)])
  rw [he, ENNReal.toReal_ofReal hpos]
  exact ⟨ENNReal.ofReal_ne_top, rfl⟩

private theorem finiteRelativeEntropy_scale {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) {r : ℝ} (hr : 0 < r) :
    finiteRelativeEntropy (r • X) (r • Y) = ENNReal.ofReal r * finiteRelativeEntropy X Y := by
  have he : supported (r • X) (r • Y) ↔ supported X Y := by
    refine ⟨fun h => ?_, fun h => supported_smul_both h hr.ne'⟩
    have hx := supported_smul_both h (inv_ne_zero hr.ne')
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, one_smul] at hx
  by_cases h : supported X Y
  · rw [finiteRelativeEntropy_eq_ofReal_relative (he.2 h), finiteRelativeEntropy_eq_ofReal_relative h,
      ← ENNReal.ofReal_mul hr.le]
    congr 1
    unfold realRelativeEntropy
    rw [relEntLog_smul_of_supported hX hY h hr, trace_real_smul_re, trace_real_smul_re]
    ring
  · have h' := fun hh => h (he.1 hh)
    unfold supported at h h'
    rw [finiteRelativeEntropy, if_neg h', finiteRelativeEntropy, if_neg h,
      ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hr))]

private theorem extendedRelativeEntropy_scale {I : Type} {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {r : ℝ} (hr : 0 < r) :
    extendedRelativeEntropyNats (r • X) (r • Y) = ENNReal.ofReal r * extendedRelativeEntropyNats X Y := by
  unfold extendedRelativeEntropyNats
  rw [ENNReal.mul_iSup]
  congr 1
  funext s
  have theorem_at_s := finiteRelativeEntropy_scale (hX.submatrix (fun i : s => i.val))
    (hY.submatrix (fun i : s => i.val)) hr
  exact theorem_at_s

private theorem partialTraceSecond_smul {I J : Type} (r : ℝ) (X : Matrix (I × J) (I × J) ℂ) :
    partialTraceSecond (r • X) = r • partialTraceSecond X := by
  ext i j
  simpa only [partialTraceSecond, Matrix.smul_apply, Complex.real_smul] using
    tsum_mul_left (f := fun a : J => X (i, a) (j, a)) (a := (r : ℂ))

private theorem partialTraceFirst_smul {I J : Type} (r : ℝ) (X : Matrix (I × J) (I × J) ℂ) :
    partialTraceFirst (r • X) = r • partialTraceFirst X := by
  ext i j
  simpa only [partialTraceFirst, Matrix.smul_apply, Complex.real_smul] using
    tsum_mul_left (f := fun a : I => X (a, i) (a, j)) (a := (r : ℂ))

private theorem trace_eq_zero_iff_matrix_zero {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef)
    (ht : Summable fun i => (X i i).re) : operatorTrace X = 0 ↔ X = 0 := by
  refine ⟨fun hz => ?_, fun hz => by simp [hz, operatorTrace]⟩
  have hn (i : I) : 0 ≤ (X i i).re := (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1
  have hh (i : I) : (X i i).re = 0 := by
    have h := ht.sum_le_tsum ({i} : Finset I) (fun i _ => hn i)
    rw [Finset.sum_singleton, show (∑' (i : I), (X i i).re) = operatorTrace X from rfl, hz] at h
    exact le_antisymm h (hn i)
  ext i j
  have hij := norm_entry_le_diag_sum hX i j
  rw [hh, hh, add_zero] at hij
  exact norm_eq_zero.mp (le_antisymm hij (norm_nonneg _))

private theorem homogeneousQmi_reference {I J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    homogeneousQmi X ≠ ⊤ ∧
    (homogeneousQmi X).toReal =
      (extendedRelativeEntropyNats X (productCoeff (1 : Matrix I I ℂ) (partialTraceFirst X))).toReal -
        traceLog (partialTraceSecond X) + (operatorTrace X) * Real.log (operatorTrace X) -
        (Fintype.card I - (1 : ℝ)) * operatorTrace X := by
  let c := operatorTrace X
  by_cases hc0 : c = 0
  · have hx0 := (trace_eq_zero_iff_matrix_zero hX ht).mp hc0
    subst X
    have hL : partialTraceFirst (0 : Matrix (I × J) (I × J) ℂ) = 0 := by
      ext i j; simp [partialTraceFirst]
    have hR : partialTraceSecond (0 : Matrix (I × J) (I × J) ℂ) = 0 := by
      ext i j; simp [partialTraceSecond]
    have hp : productCoeff (1 : Matrix I I ℂ) (0 : Matrix J J ℂ) = 0 := by
      ext i j; simp [productCoeff]
    simp [homogeneousQmi, operatorTrace, hL, hR, hp, traceLog,
      extendedRelativeEntropyNats, finiteRelativeEntropy]
  have hc : 0 < c := lt_of_le_of_ne
    (tsum_nonneg fun i => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1) (Ne.symm hc0)
  let C := partialTraceSecond X
  let D := partialTraceFirst X
  have hC : C.PosSemidef := posSemidef_leftMarginal hX ht
  have hCt : C.trace.re = c := trace_partialTraceSecond_re hX ht
  have hp := posSemidef_product_leftMarginal hX (hC.smul (inv_nonneg.mpr hc.le))
  have he : homogeneousQmi X = extendedRelativeEntropyNats X (productCoeff (c⁻¹ • C) D) := by
    unfold homogeneousQmi
    rw [if_neg hc0]
    have h (Y : Matrix (I × J) (I × J) ℂ) : ((c : ℂ)⁻¹) • Y = c⁻¹ • Y := by
      rw [← Complex.ofReal_inv]; rfl
    rw [h, qmi, partialTraceFirst_smul, partialTraceSecond_smul]
    change ENNReal.ofReal c * extendedRelativeEntropyNats (c⁻¹ • X)
      (productCoeff (c⁻¹ • C) (c⁻¹ • D)) = _
    have hp' : productCoeff (c⁻¹ • C) (c⁻¹ • D) = c⁻¹ • productCoeff (c⁻¹ • C) D := by
      ext i j
      simp only [productCoeff, Matrix.smul_apply, Complex.real_smul]
      ring
    rw [hp', extendedRelativeEntropy_scale hX hp (inv_pos.mpr hc), ← mul_assoc,
      ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  rw [he]
  obtain ⟨hfin, hR⟩ := tendsto_relativeProductReference hX ht (hC.smul (inv_nonneg.mpr hc.le)) (inv_pos.mpr hc) le_rfl
  refine ⟨hfin, ?_⟩
  rw [hR, trace_mul_log_smul_add hC le_rfl (inv_pos.mpr hc), trace_real_smul_re, hCt,
    inv_mul_cancel₀ hc.ne', Real.log_inv]
  unfold traceLog
  ring

private theorem tendsto_traceLog {I L : Type} [Fintype I] [DecidableEq I]
    {X : L → Matrix I I ℂ} {Y : Matrix I I ℂ} {l : Filter L}
    (h : Tendsto X l (𝓝 Y)) (hX : ∀ᶠ x in l, (X x).IsHermitian) (hY : Y.IsHermitian) :
    Tendsto (fun x => traceLog (X x)) l (𝓝 (traceLog Y)) := by
  cases isEmpty_or_nonempty I with
  | inl hI => simpa only [traceLog, Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty,
      Complex.zero_re] using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | inr hI =>
    let b := ‖Y‖ + 1
    have hs (M : Matrix I I ℂ) (hm : ‖M‖ ≤ b) : spectrum ℝ M ⊆ Set.Icc (-b) b := by
      intro x hx
      exact abs_le.mp ((Real.norm_eq_abs x ▸ spectrum.norm_le_norm_of_mem hx).trans hm)
    have hm : ∀ᶠ x in l, spectrum ℝ (X x) ⊆ Set.Icc (-b) b := by
      have hl : ‖Y‖ < b := by dsimp [b]; linarith
      exact ((h.norm.eventually_mem (Iio_mem_nhds hl))).mono fun x hx => hs _ hx.le
    have h' := h.cfc isCompact_Icc (fun x : ℝ => x * Real.log x) hm (hX.mono fun _ hx => hx.isSelfAdjoint)
      (hs Y (by dsimp [b]; linarith)) hY.isSelfAdjoint Real.continuous_mul_log.continuousOn
    rw [← cfc_log_mul_self hY] at h'
    refine (continuous_trace_re.continuousAt.tendsto.comp h').congr' ?_
    filter_upwards [hX] with x hx
    exact congrArg (fun M : Matrix I I ℂ => M.trace.re) (cfc_log_mul_self hx).symm

private theorem posSemidef_of_entrywise_tendsto {I L : Type} {X : L → Matrix I I ℂ}
    {Y : Matrix I I ℂ} {l : Filter L} [l.NeBot]
    (h : ∀ i j, Tendsto (fun a => X a i j) l (𝓝 (Y i j)))
    (hp : ∀ᶠ a in l, (X a).PosSemidef) : Y.PosSemidef := by
  apply posSemidef_of_finite_forms
  intro s z
  have ht : Tendsto (fun a => coordCut s (X a)) l (𝓝 (coordCut s Y)) :=
    tendsto_matrix_of_entries fun i j => h i.val j.val
  have hpos : (coordCut s Y).PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (ge_of_tendsto ht (hp.mono fun a ha => (ha.submatrix (fun i : s => i.val)).nonneg))
  have hform := hpos.dotProduct_mulVec_nonneg (fun i : s => z i.val)
  have he : star (fun i : s => z i.val) ⬝ᵥ (coordCut s Y *ᵥ fun i : s => z i.val) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * Y i j * z j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, coordCut, Matrix.submatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort s]
    simp only [mul_assoc]
  rw [he] at hform
  exact ⟨(Complex.nonneg_iff.mp hform).2.symm, (Complex.nonneg_iff.mp hform).1⟩

private theorem countableMarginalAC_hasSum {I J K : Type} {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) (p q : I × K) :
    HasSum (fun j : J => X (p.1, (j, p.2)) (q.1, (j, q.2))) (countableMarginalAC X p q) :=
  (summable_sliced hX ht ⟨_, fun _ _ h => congrArg (fun x : I × (J × K) => x.2.1) h⟩
    ⟨_, fun _ _ h => congrArg (fun x : I × (J × K) => x.2.1) h⟩).hasSum

private theorem posSemidef_countableMarginalAC {I J K : Type}
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    (countableMarginalAC X).PosSemidef := by
  let f (j : J) := X.submatrix (fun p : I × K => (p.1,(j,p.2))) (fun p : I × K => (p.1,(j,p.2)))
  apply posSemidef_of_entrywise_tendsto (l := atTop) (X := fun s : Finset J => ∑ j ∈ s, f j)
  · intro p q
    have he : Tendsto (fun s : Finset J => ∑ j ∈ s, X (p.1, (j, p.2)) (q.1, (j, q.2))) atTop
        (𝓝 (countableMarginalAC X p q)) := countableMarginalAC_hasSum hX ht p q
    simpa only [Matrix.sum_apply, f, Matrix.submatrix_apply] using he
  · exact Filter.Eventually.of_forall fun s => Matrix.posSemidef_sum s fun j _ => hX.submatrix _

private def flipMidRight (I J K : Type) : (I × K) × J ≃ I × (J × K) where
  toFun p := (p.1.1,(p.2,p.1.2))
  invFun p := ((p.1,p.2.2),p.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem diag_countableMarginalAC {I J K : Type}
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    Summable (fun p => (countableMarginalAC X p p).re) ∧
      operatorTrace (countableMarginalAC X) = operatorTrace X := by
  let f (p : (I × K) × J) := (X (flipMidRight I J K p) (flipMidRight I J K p)).re
  have hf : Summable f := (flipMidRight I J K).summable_iff.mpr ht
  have he (p : I × K) : (countableMarginalAC X p p).re = ∑' j, f (p,j) :=
    ((countableMarginalAC_hasSum hX ht p p).map Complex.reCLM Complex.continuous_re).tsum_eq.symm
  simp only [operatorTrace, he]
  exact ⟨hf.prod, hf.tsum_prod.symm.trans ((flipMidRight I J K).tsum_eq fun i => (X i i).re)⟩

private theorem leftMarginal_countableMarginalAC {I J K : Type}
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    partialTraceSecond (countableMarginalAC X) = partialTraceSecond X := by
  ext i j
  let f (a : J × K) := X (i,a) (j,a)
  have hf : Summable f := (partialTraceSecond_hasSum hX ht i j).summable
  change (∑' k : K, ∑' b : J, f (b,k)) = ∑' a : J × K, f a
  have hg : Summable fun p : K × J => f (p.2,p.1) := (Equiv.prodComm K J).summable_iff.mpr hf
  exact hg.tsum_prod.symm.trans ((Equiv.prodComm K J).tsum_eq f)

private def refEntropy {I J : Type} [DecidableEq I] (X : Matrix (I × J) (I × J) ℂ) : ℝ≥0∞ :=
  extendedRelativeEntropyNats X (productCoeff (1 : Matrix I I ℂ) (partialTraceFirst X))

private def cmiReal {I J K : Type} (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) : ℝ :=
  (homogeneousQmi X).toReal - (homogeneousQmi (countableMarginalAC X)).toReal

private theorem cmiReal_reference {I J K : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    cmiReal X = (refEntropy X).toReal - (refEntropy (countableMarginalAC X)).toReal := by
  have hm := diag_countableMarginalAC hX ht
  rw [cmiReal, (homogeneousQmi_reference hX ht).2,
    (homogeneousQmi_reference (posSemidef_countableMarginalAC hX ht) hm.1).2,
    hm.2, leftMarginal_countableMarginalAC hX ht]
  unfold refEntropy
  ring

private def restrictRight {I J L : Type} (e : L ↪ J) (X : Matrix (I × J) (I × J) ℂ) :
    Matrix (I × L) (I × L) ℂ := X.submatrix (fun i => (i.1,e i.2)) (fun i => (i.1,e i.2))

private def rectRel {I J : Type} [Fintype I] [DecidableEq I]
    (X : Matrix (I × J) (I × J) ℂ) (s : Finset J) : ℝ≥0∞ :=
  finiteRelativeEntropy (keepRight s X) ((1 : Matrix I I ℂ) ⊗ₖ trL (keepRight s X))

private theorem rectRel_mono {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) : Monotone (rectRel X) := by
  intro s t hst
  let e : I × s ↪ I × t := Function.Embedding.prodMap (Function.Embedding.refl I)
    ⟨fun v => ⟨v.val,hst v.prop⟩, fun _ _ h => Subtype.ext (congrArg (fun z : t => (z : J)) h)⟩
  have hcut : (keepRight t X).PosSemidef := hX.submatrix _
  let B := (1 : Matrix I I ℂ) ⊗ₖ trL (keepRight t X)
  have hB : B.PosSemidef := Matrix.PosSemidef.one.kronecker (trL_psd hcut)
  have hb : B.submatrix e e = (1 : Matrix I I ℂ) ⊗ₖ trL (keepRight s X) := rfl
  have ha : (keepRight t X).submatrix e e = keepRight s X := rfl
  simpa only [ha, hb, rectRel] using finiteRelativeEntropy_submatrix e hcut hB

private theorem tendsto_rectRel {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    Tendsto (rectRel X) atTop (𝓝 (refEntropy X)) := by
  have h := tendsto_rectEntropy hX (posSemidef_product_leftMarginal hX Matrix.PosSemidef.one)
  exact h.congr fun s => by rw [rectRel, keepRight_product, keepRight_partialTraceFirst]

private theorem refEntropy_iSup {I J : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    refEntropy X = ⨆ s : Finset J, rectRel X s :=
  tendsto_nhds_unique (tendsto_rectRel hX) (tendsto_atTop_iSup (rectRel_mono hX))

private theorem rectRel_restrict {I J L : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (e : L ↪ J) (s : Finset L) :
    rectRel (restrictRight e X) s = rectRel X (s.map e) := by
  let v := (Equiv.refl I).prodCongr (Finset.equivMap e s)
  have ha : (keepRight s (restrictRight e X)).PosSemidef := hX.submatrix _
  have hb := (Matrix.PosSemidef.one (n := I) (R := ℂ)).kronecker (trL_psd ha)
  have hXeq : reindex v v (keepRight s (restrictRight e X)) = keepRight (s.map e) X := by
    apply (reindex (α := ℂ) v v).symm.injective
    simp only [Equiv.symm_apply_apply]
    rfl
  have hYeq : reindex v v ((1 : Matrix I I ℂ) ⊗ₖ trL (keepRight s (restrictRight e X))) =
      (1 : Matrix I I ℂ) ⊗ₖ trL (keepRight (s.map e) X) := by
    apply (reindex (α := ℂ) v v).symm.injective
    simp only [Equiv.symm_apply_apply]
    rfl
  unfold rectRel
  rw [← hYeq, ← hXeq]
  exact (finiteRelativeEntropy_reindex v ha hb).symm

private theorem refEntropy_restrict_le {I J L : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (e : L ↪ J) :
    refEntropy (restrictRight e X) ≤ refEntropy X := by
  rw [refEntropy_iSup (show (restrictRight e X).PosSemidef from hX.submatrix _), refEntropy_iSup hX]
  exact iSup_le fun s => (rectRel_restrict hX e s).trans_le (le_iSup (rectRel X) (s.map e))

private theorem rectRel_le_restrict {I J L : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (e : L ↪ J) (s : Finset J)
    (hs : ∀ j ∈ s, j ∈ Set.range e) : rectRel X s ≤ refEntropy (restrictRight e X) := by
  classical
  obtain ⟨t, _, ht⟩ := (Finset.subset_set_image_iff (s := Set.univ) (t := s) (f := e)).mp (by
    rw [Set.image_univ]
    exact fun j hj => hs j hj)
  rw [← Finset.map_eq_image] at ht
  rw [← ht, ← rectRel_restrict hX, refEntropy_iSup (show (restrictRight e X).PosSemidef from hX.submatrix _)]
  exact le_iSup (rectRel (restrictRight e X)) t

private theorem tendsto_refEntropy_restrict {I J T : Type} [Fintype I] [DecidableEq I]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) {L : T → Type}
    (e : ∀ t, L t ↪ J) {l : Filter T} (he : ∀ s : Finset J, ∀ᶠ t in l, ∀ j ∈ s, j ∈ Set.range (e t)) :
    Tendsto (fun t => refEntropy (restrictRight (e t) X)) l (𝓝 (refEntropy X)) := by
  apply tendsto_order.2
  refine ⟨fun a ha => ?_, fun b hb => Filter.Eventually.of_forall fun t => (refEntropy_restrict_le hX (e t)).trans_lt hb⟩
  rw [refEntropy_iSup hX] at ha
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp ha
  filter_upwards [he s] with t ht
  exact hs.trans_le (rectRel_le_restrict hX (e t) s ht)

private theorem refEntropy_finite {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    (refEntropy X).toReal = realRelativeEntropy X ((1 : Matrix I I ℂ) ⊗ₖ trL X) := by
  have hsup : (⨆ s, rectRel X s) = rectRel X (Finset.univ : Finset J) :=
    le_antisymm (iSup_le fun s => rectRel_mono hX (Finset.subset_univ s)) (le_iSup _ _)
  rw [refEntropy_iSup hX, hsup]
  let eu : J ≃ ↥(Finset.univ : Finset J) :=
    ⟨fun j => ⟨j,Finset.mem_univ j⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let e := (Equiv.refl I).prodCongr eu
  have ha : reindex e e X = keepRight Finset.univ X := rfl
  have hb : reindex e e ((1 : Matrix I I ℂ) ⊗ₖ trL X) =
      (1 : Matrix I I ℂ) ⊗ₖ trL (keepRight Finset.univ X) := rfl
  have hp := (Matrix.PosSemidef.one (n := I) (R := ℂ)).kronecker (trL_psd hX)
  have hs := supported_trL_factor hX
  rw [rectRel, ← hb, ← ha]
  calc
    _ = (finiteRelativeEntropy X ((1 : Matrix I I ℂ) ⊗ₖ trL X)).toReal := by
      let _ : DecidableEq ↥(Finset.univ : Finset J) := @Subtype.instDecidableEq J _ (Classical.decEq J)
      convert congrArg ENNReal.toReal (finiteRelativeEntropy_reindex e hX hp) using 1
    _ = _ := by rw [finiteRelativeEntropy_eq_ofReal_relative hs,
      ENNReal.toReal_ofReal (realRelativeEntropy_nonneg hX hp hs)]

private theorem diag_submatrix {I L : Type} {X : Matrix I I ℂ}
    (ht : Summable fun i => (X i i).re) (e : L ↪ I) :
    Summable (fun i => (X.submatrix e e i i).re) := ht.comp_injective e.injective

private theorem trace_submatrix_le {I L : Type} {X : Matrix I I ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) (e : L ↪ I) :
    operatorTrace (X.submatrix e e) ≤ operatorTrace X :=
  (diag_submatrix ht e).tsum_le_tsum_of_inj e e.injective
    (fun i _ => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1) (fun _ => le_rfl) ht

private theorem operatorTrace_finite {I : Type} [Fintype I] (X : Matrix I I ℂ) :
    operatorTrace X = X.trace.re := by
  simp only [operatorTrace, Matrix.trace, Matrix.diag, Complex.re_sum, tsum_fintype]

private def middleEmbed {J K : Type} (s : Finset J) : s × K ↪ J × K :=
  (Function.Embedding.subtype (· ∈ s)).prodMap (Function.Embedding.refl K)

private def lastEmbed {J K : Type} (s : Finset K) : J × s ↪ J × K :=
  (Function.Embedding.refl J).prodMap (Function.Embedding.subtype (· ∈ s))

private theorem cofinal_middle {J K : Type} (s : Finset (J × K)) :
    ∀ᶠ t : Finset J in atTop, ∀ j ∈ s, j ∈ Set.range (middleEmbed (K := K) t) := by
  classical
  filter_upwards [eventually_ge_atTop (s.image Prod.fst)] with t ht x hx
  exact ⟨(⟨x.1, ht (Finset.mem_image_of_mem _ hx)⟩,x.2),rfl⟩

private theorem cofinal_last {J K : Type} (s : Finset (J × K)) :
    ∀ᶠ t : Finset K in atTop, ∀ j ∈ s, j ∈ Set.range (lastEmbed (J := J) t) := by
  classical
  filter_upwards [eventually_ge_atTop (s.image Prod.snd)] with t ht x hx
  exact ⟨(x.1,⟨x.2, ht (Finset.mem_image_of_mem _ hx)⟩),rfl⟩

private theorem cofinal_set {J : Type} (s : Finset J) :
    ∀ᶠ t : Finset J in atTop, ∀ j ∈ s, j ∈ Set.range (Function.Embedding.subtype (· ∈ t)) := by
  filter_upwards [eventually_ge_atTop s] with t ht j hj
  exact ⟨⟨j,ht hj⟩,rfl⟩

private theorem cmiReal_finite {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) :
    cmiReal X = finiteCmi X := by
  have hm : (trM X).PosSemidef := by rw [trM_eq]; exact trL_psd (hX.submatrix _)
  have hM : countableMarginalAC X = trM X := by
    ext i j; simp [countableMarginalAC, trM, tsum_fintype]
  rw [cmiReal_reference hX (Summable.of_finite), hM, refEntropy_finite hX, refEntropy_finite hm,
    relativeIdentityReference hX, relativeIdentityReference hm, trL_trM,
    ← trL_trace (trM X), trL_trM, trL_trace (trL X), trL_trace X]
  unfold finiteCmi
  ring

private theorem tendsto_cmiReal_middle {I J K : Type} [Fintype I] [Fintype K] [Nonempty I]
    [DecidableEq I] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun i => (X i i).re) :
    Tendsto (fun s : Finset J => finiteCmi (restrictRight (middleEmbed (K := K) s) X))
      atTop (𝓝 (cmiReal X)) := by
  let cut (s : Finset J) := restrictRight (middleEmbed (K := K) s) X
  have hp (s : Finset J) : (cut s).PosSemidef := hX.submatrix _
  have hD := (ENNReal.continuousAt_toReal (tendsto_referenceReal hX ht).1).tendsto.comp
    (tendsto_refEntropy_restrict hX (middleEmbed (J := J) (K := K)) cofinal_middle)
  have hM : Tendsto (fun s : Finset J => trM (cut s)) atTop (𝓝 (countableMarginalAC X)) := by
    apply tendsto_matrix_of_entries
    intro p q
    have hl : Tendsto (fun s : Finset J => ∑ j ∈ s, X (p.1,(j,p.2)) (q.1,(j,q.2))) atTop
        (𝓝 (countableMarginalAC X p q)) := countableMarginalAC_hasSum hX ht p q
    exact hl.congr fun s => (Finset.sum_coe_sort s (fun j => X (p.1,(j,p.2)) (q.1,(j,q.2)))).symm
  have hmp : (countableMarginalAC X).PosSemidef := posSemidef_countableMarginalAC hX ht
  have hmp' (s : Finset J) : (trM (cut s)).PosSemidef := by
    rw [trM_eq]
    exact trL_psd ((hp s).submatrix _)
  have hL : Continuous (trL (I := I) (J := K)) := by
    apply continuous_matrix
    intro i j
    exact continuous_finsetSum _ fun a _ => (Matrix.entryLinearMap ℂ ℂ (a,i) (a,j)).continuous_of_finiteDimensional
  have hA := tendsto_traceLog hM (.of_forall fun s => (hmp' s).1) hmp.1
  have hB := tendsto_traceLog (hL.continuousAt.tendsto.comp hM)
    (.of_forall fun s => (trL_psd (hmp' s)).1) (trL_psd hmp).1
  have hC := (continuous_trace_re.continuousAt.tendsto.comp hM).const_mul (Fintype.card I - (1 : ℝ))
  rw [cmiReal_reference hX ht, refEntropy_finite hmp, relativeIdentityReference hmp]
  refine (hD.sub ((hA.sub hB).add hC)).congr fun s => ?_
  have hM' : countableMarginalAC (cut s) = trM (cut s) := by
    ext i j; simp [countableMarginalAC, trM, tsum_fintype]
  rw [← cmiReal_finite (hp s), cmiReal_reference (hp s) (Summable.of_finite), hM',
    refEntropy_finite (hmp' s), relativeIdentityReference (hmp' s)]
  rfl

private theorem tendsto_cmiReal_last {I J K : Type} [Fintype I] [Nonempty I]
    [DecidableEq I] {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun i => (X i i).re) :
    Tendsto (fun s : Finset K => cmiReal (restrictRight (lastEmbed (J := J) s) X))
      atTop (𝓝 (cmiReal X)) := by
  have hD := (ENNReal.continuousAt_toReal (tendsto_referenceReal hX ht).1).tendsto.comp
    (tendsto_refEntropy_restrict hX (lastEmbed (J := J) (K := K)) cofinal_last)
  have hmp := posSemidef_countableMarginalAC hX ht
  have hmt := (diag_countableMarginalAC hX ht).1
  have hE := (ENNReal.continuousAt_toReal (tendsto_referenceReal hmp hmt).1).tendsto.comp
    (tendsto_refEntropy_restrict hmp (fun s : Finset K => Function.Embedding.subtype (· ∈ s)) cofinal_set)
  rw [cmiReal_reference hX ht]
  refine (hD.sub hE).congr fun s => ?_
  let e := (Function.Embedding.refl I).prodMap (lastEmbed (J := J) s)
  have hp : (restrictRight (lastEmbed (J := J) s) X).PosSemidef := hX.submatrix e
  have hts : Summable fun i => (restrictRight (lastEmbed (J := J) s) X i i).re := diag_submatrix ht e
  rw [cmiReal_reference hp hts]
  rfl

private theorem diag_mixture {I : Type} {X Y : Matrix I I ℂ}
    (hx : Summable fun i => (X i i).re) (hy : Summable fun i => (Y i i).re) (p : ℝ) :
    Summable fun i => ((p • X + (1 - p) • Y) i i).re := by
  simpa [Complex.real_smul, Complex.mul_re, Complex.add_re] using
    (hx.mul_left p).add (hy.mul_left (1 - p))

private theorem trace_mixing_error {p a b : ℝ} (hp : 0 < p) (hpone : p < 1) (ha : a ≤ 1) (hb : b ≤ 1) :
    -(p * Real.log p) * a - ((1 - p) * Real.log (1 - p)) * b ≤ Real.binEntropy p := by
  have h₁ : 0 ≤ -(p * Real.log p) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hpone.le))
  have h₂ : 0 ≤ -((1 - p) * Real.log (1 - p)) := by
    apply neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpone.le) _)
    exact Real.log_nonpos (sub_nonneg.mpr hpone.le) (by linarith)
  have h₁' := mul_le_mul_of_nonneg_left ha h₁
  have h₂' := mul_le_mul_of_nonneg_left hb h₂
  unfold Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  linarith

private theorem cmiReal_mixing_finiteConditioning {I J K : Type} [Fintype I] [Fintype K] [Nonempty I]
    [DecidableEq I] [DecidableEq K] {X Y : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Summable fun i => (X i i).re) (htY : Summable fun i => (Y i i).re)
    (hmX : operatorTrace X ≤ 1) (hmY : operatorTrace Y ≤ 1) (p : ℝ) (hp : 0 < p) (hpone : p < 1) :
    p * cmiReal X + (1 - p) * cmiReal Y ≤ cmiReal (p • X + (1 - p) • Y) + Real.binEntropy p := by
  let Z := p • X + (1 - p) • Y
  have hZ : Z.PosSemidef := (hX.smul hp.le).add (hY.smul (sub_nonneg.mpr hpone.le))
  have htx := tendsto_cmiReal_middle hX htX
  have hty := tendsto_cmiReal_middle hY htY
  have htz := tendsto_cmiReal_middle hZ (diag_mixture htX htY p)
  refine le_of_tendsto_of_tendsto ((htx.const_mul p).add (hty.const_mul (1 - p)))
    (htz.add_const (Real.binEntropy p)) (Filter.Eventually.of_forall fun s => ?_)
  let e := (Function.Embedding.refl I).prodMap (middleEmbed (K := K) s)
  let A := restrictRight (middleEmbed (K := K) s) X
  let B := restrictRight (middleEmbed (K := K) s) Y
  have ha : A.PosSemidef := hX.submatrix e
  have hb : B.PosSemidef := hY.submatrix e
  have hma : A.trace.re ≤ 1 := (operatorTrace_finite A) ▸ (trace_submatrix_le hX htX e).trans hmX
  have hmb : B.trace.re ≤ 1 := (operatorTrace_finite B) ▸ (trace_submatrix_le hY htY e).trans hmY
  change p * finiteCmi A + (1 - p) * finiteCmi B ≤
    finiteCmi (p • A + (1 - p) • B) + Real.binEntropy p
  exact (finiteCmi_mixing ha hb p hp hpone).trans (by linarith [trace_mixing_error hp hpone hma hmb])

private theorem cmiReal_mixing {I J K : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X Y : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Summable fun i => (X i i).re) (htY : Summable fun i => (Y i i).re)
    (hmX : operatorTrace X ≤ 1) (hmY : operatorTrace Y ≤ 1) (p : ℝ) (hp : 0 < p) (hpone : p < 1) :
    p * cmiReal X + (1 - p) * cmiReal Y ≤ cmiReal (p • X + (1 - p) • Y) + Real.binEntropy p := by
  let Z := p • X + (1 - p) • Y
  have hZ : Z.PosSemidef := (hX.smul hp.le).add (hY.smul (sub_nonneg.mpr hpone.le))
  have htx := tendsto_cmiReal_last hX htX
  have hty := tendsto_cmiReal_last hY htY
  have htz := tendsto_cmiReal_last hZ (diag_mixture htX htY p)
  refine le_of_tendsto_of_tendsto ((htx.const_mul p).add (hty.const_mul (1 - p)))
    (htz.add_const (Real.binEntropy p)) (Filter.Eventually.of_forall fun s => ?_)
  let e := (Function.Embedding.refl I).prodMap (lastEmbed (J := J) s)
  let A := restrictRight (lastEmbed (J := J) s) X
  let B := restrictRight (lastEmbed (J := J) s) Y
  have ha : A.PosSemidef := hX.submatrix e
  have hb : B.PosSemidef := hY.submatrix e
  have hta : Summable fun i => (A i i).re := diag_submatrix htX e
  have htb : Summable fun i => (B i i).re := diag_submatrix htY e
  have hma : operatorTrace A ≤ 1 := (trace_submatrix_le hX htX e).trans hmX
  have hmb : operatorTrace B ≤ 1 := (trace_submatrix_le hY htY e).trans hmY
  exact cmiReal_mixing_finiteConditioning ha hb hta htb hma hmb p hp hpone

private def cmiReference {I J K : Type} [Fintype J] [DecidableEq J]
    (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) : Matrix (I × (J × K)) (I × (J × K)) ℂ :=
  reindex (midEquiv I J K).symm (midEquiv I J K).symm ((1 : Matrix J J ℂ) ⊗ₖ trM X)

private theorem cmiReference_apply {I J K : Type} [Fintype J] [DecidableEq J]
    (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) (i j : I × (J × K)) :
    cmiReference X i j = (if i.2.1 = j.2.1 then trM X (i.1,i.2.2) (j.1,j.2.2) else 0) := by
  simp [cmiReference, midEquiv, Matrix.one_apply, ite_mul]

private theorem posSemidef_cmiReference {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) :
    (cmiReference X).PosSemidef := by
  have hM : (trM X).PosSemidef := by rw [trM_eq]; exact trL_psd (hX.submatrix _)
  exact (Matrix.PosSemidef.one.kronecker hM).submatrix _

private theorem supported_cmiReference {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) :
    supported X (cmiReference X) := by
  apply (reindex_supported (midEquiv I J K)).1
  have he : reindex (midEquiv I J K) (midEquiv I J K) (cmiReference X) =
      (1 : Matrix J J ℂ) ⊗ₖ trM X := by
    exact (reindex (midEquiv I J K) (midEquiv I J K)).apply_symm_apply _
  rw [he]
  exact supported_trL_factor (hX.submatrix (midEquiv I J K).symm)

private theorem cmiReference_trL {I J K : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) :
    trL (cmiReference X) = (1 : Matrix J J ℂ) ⊗ₖ trL (trL X) := by
  ext ⟨b,c⟩ ⟨b',c'⟩
  change (∑ i : I, cmiReference X (i,(b,c)) (i,(b',c'))) = _
  simp_rw [cmiReference_apply]
  change (∑ i : I, if b = b' then trM X (i,c) (i,c') else 0) = _
  by_cases h : b = b'
  · simp only [h, if_true, Matrix.kronecker_apply, Matrix.one_apply, one_mul]
    exact congrFun (congrFun (trL_trM X) c) c'
  · simp [h, Matrix.one_apply]

private theorem realRelativeEntropy_reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) {X Y : Matrix I I ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hs : supported X Y) :
    realRelativeEntropy (reindex e e X) (reindex e e Y) = realRelativeEntropy X Y := by
  let X' := reindex e e X
  let Y' := reindex e e Y
  have hs' := (reindex_supported e).2 hs
  have h := finiteRelativeEntropy_reindex e hx hy
  rw [finiteRelativeEntropy_eq_ofReal_relative hs', finiteRelativeEntropy_eq_ofReal_relative hs] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (realRelativeEntropy_nonneg (hx.submatrix _) (hy.submatrix _) hs')
    (realRelativeEntropy_nonneg hx hy hs)).1 h

private theorem realRelativeEntropy_channel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (N : WildeQIT.QChannel I J) {X Y : Matrix I I ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hs : supported X Y) :
    realRelativeEntropy (N.apply X) (N.apply Y) ≤ realRelativeEntropy X Y := by
  have h := (relEntLog_channel_of_supported N hx hy hs).2
  unfold realRelativeEntropy
  rw [channel_trace, channel_trace]
  linarith

private theorem finiteCmi_reference {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) :
    finiteCmi X = realRelativeEntropy X (cmiReference X) -
      realRelativeEntropy (trL X) ((1 : Matrix J J ℂ) ⊗ₖ trL (trL X)) := by
  let e := midEquiv I J K
  have hX' : (reindex e e X).PosSemidef := hX.submatrix _
  have hre := realRelativeEntropy_reindex e hX (posSemidef_cmiReference hX) (supported_cmiReference hX)
  have he : reindex e e (cmiReference X) = (1 : Matrix J J ℂ) ⊗ₖ trL (reindex e e X) :=
    (reindex e e).apply_symm_apply _
  rw [he, relativeIdentityReference hX', traceLog_reindex e hX, reindex_trace e] at hre
  rw [← hre, relativeIdentityReference (trL_psd hX), trL_trace]
  unfold finiteCmi
  have hM : trL (reindex e e X) = trM X := rfl
  rw [hM]
  ring

private theorem finiteCmi_nonneg {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) : 0 ≤ finiteCmi X := by
  have h := realRelativeEntropy_channel traceLeftChannel hX (posSemidef_cmiReference hX) (supported_cmiReference hX)
  rw [traceLeftChannel_apply, traceLeftChannel_apply, cmiReference_trL] at h
  rw [finiteCmi_reference hX]
  exact sub_nonneg.mpr h

private theorem cmiReal_nonneg_finiteConditioning {I J K : Type} [Fintype I] [Fintype K] [Nonempty I]
    [DecidableEq I] [DecidableEq K] {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) : 0 ≤ cmiReal X :=
  ge_of_tendsto (tendsto_cmiReal_middle hX ht) (.of_forall fun s =>
    finiteCmi_nonneg (show (restrictRight (middleEmbed (K := K) s) X).PosSemidef from hX.submatrix _))

private theorem cmiReal_nonneg {I J K : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) : 0 ≤ cmiReal X :=
  ge_of_tendsto (tendsto_cmiReal_last hX ht) (.of_forall fun s =>
    cmiReal_nonneg_finiteConditioning
      (show (restrictRight (lastEmbed (J := J) s) X).PosSemidef from hX.submatrix _)
      (diag_submatrix ht (Function.Embedding.prodMap (Function.Embedding.refl I) (lastEmbed (J := J) s))))

private def pinchKraus {I : Type} [DecidableEq I] (color : I → Bool) (b : Bool) : Matrix I I ℂ :=
  diagonal (fun i => if color i = b then 1 else 0)

private theorem pinchKraus_adjoint {I : Type} [DecidableEq I] (color : I → Bool) (b : Bool) :
    (pinchKraus color b)ᴴ = pinchKraus color b := by
  rw [pinchKraus, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  by_cases h : color i = b <;> simp [h]

private def pinchChannel {I : Type} [Fintype I] [DecidableEq I] (color : I → Bool) : WildeQIT.QChannel I I where
  ι := Bool
  K := pinchKraus color
  complete := by
    rw [Fintype.sum_bool, pinchKraus_adjoint, pinchKraus_adjoint]
    ext i j
    by_cases h : i = j
    · subst j
      cases hh : color i <;> simp [pinchKraus, Matrix.diagonal_mul_diagonal, hh]
    · simp [pinchKraus, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply_ne _ h, h]

private theorem pinchChannel_apply {I : Type} [Fintype I] [DecidableEq I] (color : I → Bool)
    (X : Matrix I I ℂ) (i j : I) :
    (pinchChannel color).apply X i j = if color i = color j then X i j else 0 := by
  change (∑ b : Bool, pinchKraus color b * X * (pinchKraus color b)ᴴ) i j = _
  rw [Fintype.sum_bool, pinchKraus_adjoint, pinchKraus_adjoint]
  simp only [pinchKraus, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases color i <;> cases color j <;> simp

private theorem finiteCmi_pinch {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) (color : I → Bool) :
    finiteCmi ((pinchChannel (color ∘ Prod.fst)).apply X) ≤ finiteCmi X := by
  let N := pinchChannel (color ∘ Prod.fst : I × (J × K) → Bool)
  have ht : trL (N.apply X) = trL X := by
    ext a b
    simp [trL, N, pinchChannel_apply]
  have hr : cmiReference (N.apply X) = N.apply (cmiReference X) := by
    ext ⟨i,b,c⟩ ⟨i',b',c'⟩
    simp only [cmiReference_apply, trM, N, pinchChannel_apply, Function.comp_apply]
    by_cases H : color i = color i' <;> simp [H]
  rw [finiteCmi_reference hX, finiteCmi_reference (channel_psd N hX)]
  change realRelativeEntropy (N.apply X) (cmiReference (N.apply X)) -
    realRelativeEntropy (trL (N.apply X)) ((1 : Matrix J J ℂ) ⊗ₖ trL (trL (N.apply X))) ≤ _
  rw [ht, hr]
  exact sub_le_sub_right (realRelativeEntropy_channel N hX (posSemidef_cmiReference hX)
    (supported_cmiReference hX)) _

private def leftBranch {I L A : Type} (e : L → I) (X : Matrix (I × A) (I × A) ℂ) :
    Matrix (L × A) (L × A) ℂ :=
  X.submatrix (fun i => (e i.1,i.2)) (fun i => (e i.1,i.2))

private theorem traceLog_blocks {I L : Type} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    {A : Matrix I I ℂ} {B : Matrix L L ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceLog (fromBlocks A 0 0 B) = traceLog A + traceLog B := by
  simp [traceLog, fromBlocks_cfc _ hA hB, fromBlocks_multiply, trace_fromBlocks, Complex.add_re]

private theorem traceLog_pinch {I L A : Type} [Fintype I] [Fintype L] [Fintype A]
    [DecidableEq I] [DecidableEq L] [DecidableEq A] {X : Matrix ((I ⊕ L) × A) ((I ⊕ L) × A) ℂ}
    (hX : X.PosSemidef) :
    traceLog ((pinchChannel (Sum.isLeft ∘ Prod.fst)).apply X) =
      traceLog (leftBranch Sum.inl X) + traceLog (leftBranch Sum.inr X) := by
  let e := Equiv.sumProdDistrib I L A
  let P := (pinchChannel (Sum.isLeft ∘ Prod.fst)).apply X
  have hp : P.PosSemidef := channel_psd _ hX
  have hb : reindex e e P = fromBlocks (leftBranch Sum.inl X) 0 0 (leftBranch Sum.inr X) := by
    ext (i | i) (j | j) <;> simp [P, e, pinchChannel_apply, leftBranch]
  rw [← traceLog_reindex e hp, hb]
  exact traceLog_blocks (hX.submatrix _) (hX.submatrix _)

private theorem trM_pinch {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) (color : I → Bool) :
    trM ((pinchChannel (color ∘ Prod.fst)).apply X) = (pinchChannel (color ∘ Prod.fst)).apply (trM X) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  dsimp only [trM]
  simp_rw [pinchChannel_apply, Function.comp_apply]
  by_cases h : color i = color j <;> simp [h, trM]

private theorem trL_pinch_sum {I L A : Type} [Fintype I] [Fintype L] [Fintype A]
    [DecidableEq I] [DecidableEq L] [DecidableEq A] (X : Matrix ((I ⊕ L) × A) ((I ⊕ L) × A) ℂ) :
    trL ((pinchChannel (Sum.isLeft ∘ Prod.fst)).apply X) =
      trL (leftBranch Sum.inl X) + trL (leftBranch Sum.inr X) := by
  ext i j
  simp [trL, pinchChannel_apply, Fintype.sum_sum_type, leftBranch]

private theorem traceLog_add_gap {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (N : WildeQIT.QChannel I J) {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    traceLog (N.apply A) + traceLog (N.apply B) - traceLog (N.apply (A + B)) ≤
      traceLog A + traceLog B - traceLog (A + B) := by
  have h := relEntLog_ensemble_channel N ha hb
  rw [channel_add]
  simp only [relEntLog, Matrix.add_mul, Matrix.trace_add, Complex.add_re] at h
  simp only [traceLog, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  linarith

private theorem finiteCmi_split_left {I L J K : Type} [Fintype I] [Fintype L] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq L] [DecidableEq J] [DecidableEq K]
    {X : Matrix ((I ⊕ L) × (J × K)) ((I ⊕ L) × (J × K)) ℂ} (hX : X.PosSemidef) :
    finiteCmi (leftBranch Sum.inl X) + finiteCmi (leftBranch Sum.inr X) ≤ finiteCmi X := by
  let A := leftBranch Sum.inl X
  let B := leftBranch Sum.inr X
  have hA : A.PosSemidef := hX.submatrix _
  have hB : B.PosSemidef := hX.submatrix _
  let P := (pinchChannel (Sum.isLeft ∘ Prod.fst)).apply X
  have hP : finiteCmi P ≤ finiteCmi X := finiteCmi_pinch hX Sum.isLeft
  apply le_trans _ hP
  have hM : (trM X).PosSemidef := by rw [trM_eq]; exact trL_psd (hX.submatrix _)
  have hGap := traceLog_add_gap (traceLeftChannel (I := J) (J := K)) (trL_psd hA) (trL_psd hB)
  simp only [traceLeftChannel_apply] at hGap
  have heA : leftBranch Sum.inl (trM X) = trM A := rfl
  have heB : leftBranch Sum.inr (trM X) = trM B := rfl
  change finiteCmi A + finiteCmi B ≤ finiteCmi P
  unfold finiteCmi P
  rw [traceLog_pinch hX, trM_pinch, traceLog_pinch hM, heA, heB, trL_pinch_sum]
  linarith

private theorem trL_leftEquiv {I L A : Type} [Fintype I] [Fintype L]
    (e : L ≃ I) (X : Matrix (I × A) (I × A) ℂ) : trL (leftBranch e X) = trL X := by
  ext i j
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem finiteCmi_leftEquiv {I L J K : Type} [Fintype I] [Fintype L] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq L] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) (e : L ≃ I) :
    finiteCmi (leftBranch e X) = finiteCmi X := by
  have hM : (trM X).PosSemidef := by rw [trM_eq]; exact trL_psd (hX.submatrix _)
  have he : trM (leftBranch e X) = leftBranch e (trM X) := rfl
  have hX' : leftBranch e X = reindex (e.symm.prodCongr (Equiv.refl (J × K)))
      (e.symm.prodCongr (Equiv.refl (J × K))) X := rfl
  have hM' : leftBranch e (trM X) = reindex (e.symm.prodCongr (Equiv.refl K))
      (e.symm.prodCongr (Equiv.refl K)) (trM X) := rfl
  unfold finiteCmi
  rw [he, trL_leftEquiv e, hX', hM', traceLog_reindex _ hX, traceLog_reindex _ hM]

private theorem finiteCmi_leftBranch {I L J K : Type} [Fintype I] [Fintype L] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq L] [DecidableEq J] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) (e : L ↪ I) :
    finiteCmi (leftBranch e X) ≤ finiteCmi X := by
  let R := Set.range e
  let _ : DecidablePred (· ∈ R) := Classical.decPred _
  let eqv : L ⊕ ↥Rᶜ ≃ I := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl ↥Rᶜ)).trans
    (Equiv.Set.sumCompl R)
  let A := leftBranch eqv X
  have hA : A.PosSemidef := hX.submatrix _
  have hleft : leftBranch Sum.inl A = leftBranch e X := rfl
  have hright : (leftBranch Sum.inr A).PosSemidef := hA.submatrix _
  have h := finiteCmi_split_left hA
  rw [hleft, finiteCmi_leftEquiv hX eqv] at h
  linarith [finiteCmi_nonneg hright]

private theorem cmiReal_leftBranch_finiteConditioning {I L J K : Type} [Fintype I] [Fintype L] [Fintype K]
    [Nonempty I] [Nonempty L] [DecidableEq I] [DecidableEq L] [DecidableEq K]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun i => (X i i).re) (e : L ↪ I) : cmiReal (leftBranch e X) ≤ cmiReal X := by
  let m := e.prodMap (Function.Embedding.refl (J × K))
  have hB : (leftBranch e X).PosSemidef := hX.submatrix m
  have htB : Summable fun i => (leftBranch e X i i).re := diag_submatrix ht m
  refine le_of_tendsto_of_tendsto (tendsto_cmiReal_middle hB htB) (tendsto_cmiReal_middle hX ht)
    (.of_forall fun s => ?_)
  have hcut : (restrictRight (middleEmbed (K := K) s) X).PosSemidef := hX.submatrix _
  exact finiteCmi_leftBranch hcut e

private theorem cmiReal_leftBranch {I L J K : Type} [Fintype I] [Fintype L]
    [Nonempty I] [Nonempty L] [DecidableEq I] [DecidableEq L]
    {X : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun i => (X i i).re) (e : L ↪ I) : cmiReal (leftBranch e X) ≤ cmiReal X := by
  let m := e.prodMap (Function.Embedding.refl (J × K))
  have hB : (leftBranch e X).PosSemidef := hX.submatrix m
  have htB : Summable fun i => (leftBranch e X i i).re := diag_submatrix ht m
  refine le_of_tendsto_of_tendsto (tendsto_cmiReal_last hB htB) (tendsto_cmiReal_last hX ht)
    (.of_forall fun s => ?_)
  let cut := restrictRight (lastEmbed (J := J) s) X
  have hcut : cut.PosSemidef := hX.submatrix _
  have htt : Summable fun i => (cut i i).re := diag_submatrix ht
    ((Function.Embedding.refl I).prodMap (lastEmbed (J := J) s))
  exact cmiReal_leftBranch_finiteConditioning hcut htt e

private theorem finiteRelativeEntropy_contraction {I L : Type} [Fintype I] [Fintype L]
    [DecidableEq I] [DecidableEq L] (K : Matrix L I ℂ) (hK : Kᴴ * K ≤ 1)
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy (K * A * Kᴴ) (K * B * Kᴴ) ≤ finiteRelativeEntropy A B := by
  let T := CFC.sqrt (1 - Kᴴ * K)
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let V := Matrix.fromRows K T
  have hV : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      hT.1.eq, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hK)]
    abel
  let N : WildeQIT.QChannel I (L ⊕ I) := ⟨Unit, fun _ => V, by simpa using hV⟩
  have he (X : Matrix I I ℂ) : N.apply X = V * X * Vᴴ := by
    simp [N, WildeQIT.QChannel.apply]
  have he' (X : Matrix I I ℂ) : (V * X * Vᴴ).toBlocks₁₁ = K * X * Kᴴ := by
    simp [V, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  have hD := finiteRelativeEntropy_channel N hA hB
  have hC := relativeEntropy_compressBlock (channel_psd N hA) (channel_psd N hB)
  rw [he A, he B, he' A, he' B] at hC
  rw [he A, he B] at hD
  exact hC.trans hD

private theorem contraction_of_norm_le_one {I L : Type} [Fintype I] [Fintype L]
    [DecidableEq I] (K : Matrix L I ℂ) (h : ‖K‖ ≤ 1) : Kᴴ * K ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self K).nonneg).mp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg K]

private theorem norm_le_one_of_contraction {I L : Type} [Fintype I] [Fintype L]
    [DecidableEq I] (K : Matrix L I ℂ) (h : Kᴴ * K ≤ 1) : ‖K‖ ≤ 1 := by
  have h' := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self K).nonneg).mpr h
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h'
  nlinarith [norm_nonneg K]

private theorem relativeEntropy_contraction_lower {I L : Type} [Fintype I] [Fintype L]
    [DecidableEq I] [DecidableEq L] (K : Matrix L I ℂ) (hK : Kᴴ * K ≤ 1) {r : ℝ} (hr : 0 < r)
    (hlo : r • (1 : Matrix I I ℂ) ≤ Kᴴ * K)
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ENNReal.ofReal (r ^ 2) * finiteRelativeEntropy A B ≤ finiteRelativeEntropy (K * A * Kᴴ) (K * B * Kᴴ) := by
  let G := Kᴴ * K
  let G' := r⁻¹ • G
  have hG' : (1 : Matrix I I ℂ) ≤ G' := by
    have h := smul_le_smul_of_nonneg_left hlo (inv_nonneg.mpr hr.le)
    rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
  have hgd : G'.PosDef := by
    have h := Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp hG')
    rwa [add_comm, sub_add_cancel] at h
  let u := hgd.isUnit.unit
  let H := (↑u⁻¹ : Matrix I I ℂ)
  have hHU : H * G' = 1 := Units.inv_mul u
  have hHpos : 0 ≤ H := CFC.inv_nonneg_of_nonneg u hgd.posSemidef.nonneg
  have hH : ‖H‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg H hHpos).mpr (CStarAlgebra.inv_le_one hG')
  have hHG : H * G = r • 1 := by
    have he : G = r • G' := by dsimp only [G']; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [he, Matrix.mul_smul, hHU]
  let W := H * Kᴴ
  have hW : Wᴴ * W ≤ 1 := by
    apply contraction_of_norm_le_one W
    calc
      ‖W‖ ≤ ‖H‖ * ‖Kᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hH (by rw [Matrix.l2_opNorm_conjTranspose]; exact norm_le_one_of_contraction K hK)
        (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have he (X : Matrix I I ℂ) : W * (K * X * Kᴴ) * Wᴴ = r ^ 2 • X := by
    have hWK : W * K = r • 1 := by rw [← hHG, ← Matrix.mul_assoc]
    calc
      _ = (W * K) * X * (W * K)ᴴ := by
        rw [show (W * K)ᴴ = Kᴴ * Wᴴ from Matrix.conjTranspose_mul _ _]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hWK, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← pow_two]
  have hd := finiteRelativeEntropy_contraction W hW (hA.mul_mul_conjTranspose_same K)
    (hB.mul_mul_conjTranspose_same K)
  rw [he, he, finiteRelativeEntropy_scale hA hB (pow_pos hr _)] at hd
  exact hd

private def IsometricColumns {I E : Type} [DecidableEq E] (V : Matrix I E ℂ) : Prop :=
  ∀ a b : E, HasSum (fun i => star (V i a) * V i b) ((1 : Matrix E E ℂ) a b)

private def cutRows {I E : Type} (V : Matrix I E ℂ) (s : Finset I) : Matrix s E ℂ :=
  V.submatrix Subtype.val id

private theorem isometricColumns_gram_tendsto {I E : Type} [Fintype E] [DecidableEq E]
    {V : Matrix I E ℂ} (hV : IsometricColumns V) :
    Tendsto (fun s : Finset I => (cutRows V s)ᴴ * cutRows V s) atTop (𝓝 1) := by
  apply tendsto_matrix_of_entries
  intro a b
  have h : Tendsto (fun s : Finset I => ∑ i ∈ s, star (V i a) * V i b) atTop (𝓝 ((1 : Matrix E E ℂ) a b)) := hV a b
  exact h.congr fun s => (Finset.sum_coe_sort s (fun i => star (V i a) * V i b)).symm

private theorem isometricColumns_gram_le {I E : Type} [Fintype E] [DecidableEq E]
    {V : Matrix I E ℂ} (hV : IsometricColumns V) (s : Finset I) : (cutRows V s)ᴴ * cutRows V s ≤ 1 := by
  let Z (i : I) : Matrix E E ℂ := Matrix.vecMulVec (star (V i)) (V i)
  have he (s : Finset I) : (cutRows V s)ᴴ * cutRows V s = ∑ i ∈ s, Z i := by
    ext a b
    simp only [Matrix.sum_apply]
    exact Finset.sum_coe_sort s (fun i => star (V i a) * V i b)
  apply ge_of_tendsto (isometricColumns_gram_tendsto hV)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [he, he]
  exact Finset.sum_le_sum_of_subset_of_nonneg ht fun i _ _ => (Matrix.posSemidef_vecMulVec_star_self (V i)).nonneg

private theorem isometricColumns_gram_eventually_ge {I E : Type} [Fintype E] [DecidableEq E]
    {V : Matrix I E ℂ} (hV : IsometricColumns V) {r : ℝ} (hr : r < 1) :
    ∀ᶠ s : Finset I in atTop, r • (1 : Matrix E E ℂ) ≤ (cutRows V s)ᴴ * cutRows V s := by
  have hn : Tendsto (fun s : Finset I => ‖(1 : Matrix E E ℂ) - (cutRows V s)ᴴ * cutRows V s‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := (1 : Matrix E E ℂ))).sub (isometricColumns_gram_tendsto hV)).norm
  filter_upwards [hn.eventually_mem (Iio_mem_nhds (sub_pos.mpr hr))] with s hs
  let G := (cutRows V s)ᴴ * cutRows V s
  have hsub : IsSelfAdjoint (1 - G) := .of_nonneg (sub_nonneg.mpr (isometricColumns_gram_le hV s))
  have hs' : ‖1 - G‖ ≤ 1 - r := le_of_lt hs
  have hl : 1 - G ≤ (1 - r) • (1 : Matrix E E ℂ) := by
    exact (hsub.le_algebraMap_norm_self.trans (algebraMap_mono (α := ℝ) (Matrix E E ℂ) hs')).trans_eq
      (Algebra.algebraMap_eq_smul_one _)
  rw [Matrix.le_iff]
  have he : G - r • (1 : Matrix E E ℂ) = (1 - r) • 1 - (1 - G) := by module
  rw [he]
  exact Matrix.le_iff.mp hl

private theorem extendedRelativeEntropy_isometricColumns {I E : Type} [Fintype E] [DecidableEq E]
    {V : Matrix I E ℂ} (hV : IsometricColumns V) {X Y : Matrix E E ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    extendedRelativeEntropyNats (V * X * Vᴴ) (V * Y * Vᴴ) = finiteRelativeEntropy X Y := by
  let f (s : Finset I) := coordEntropy s (V * X * Vᴴ) (V * Y * Vᴴ)
  have hf (s : Finset I) : f s = finiteRelativeEntropy (cutRows V s * X * (cutRows V s)ᴴ)
      (cutRows V s * Y * (cutRows V s)ᴴ) := rfl
  unfold extendedRelativeEntropyNats
  change (⨆ s, f s) = _
  refine le_antisymm (iSup_le fun s => ?_) ?_
  · rw [hf]
    exact finiteRelativeEntropy_contraction (cutRows V s) (isometricColumns_gram_le hV s) hX hY
  · have hr (r : ℝ) (hp : 0 < r) (hlt : r < 1) :
        ENNReal.ofReal (r ^ 2) * finiteRelativeEntropy X Y ≤ ⨆ s, f s := by
      obtain ⟨s, hs⟩ := (isometricColumns_gram_eventually_ge hV hlt).exists
      exact (relativeEntropy_contraction_lower (cutRows V s) (isometricColumns_gram_le hV s) hp hs hX hY).trans
        ((hf s).symm.trans_le (le_iSup f s))
    have he : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2)) (𝓝[<] 1) (𝓝 1) := by
      have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (r ^ 2)) :=
        ENNReal.continuous_ofReal.comp (continuous_id.pow 2)
      simpa using (hcont.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Set.Iio 1) |>.tendsto
    have hfin := ENNReal.Tendsto.mul_const (b := finiteRelativeEntropy X Y) he (Or.inl one_ne_zero)
    rw [one_mul] at hfin
    apply le_of_tendsto hfin
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (1 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hlt hp
    exact hr r hp hlt

private theorem coordEntropy_submatrix_eq {I L : Type} (e : L ↪ I) (s : Finset L)
    {X Y : Matrix I I ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    coordEntropy s (X.submatrix e e) (Y.submatrix e e) = coordEntropy (s.map e) X Y := by
  let v := Finset.equivMap e s
  have hx : (coordCut s (X.submatrix e e)).PosSemidef := hX.submatrix _
  have hy : (coordCut s (Y.submatrix e e)).PosSemidef := hY.submatrix _
  have he (M : Matrix I I ℂ) : reindex v v (coordCut s (M.submatrix e e)) = coordCut (s.map e) M := by
    apply (reindex (α := ℂ) v v).symm.injective
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [coordEntropy, coordEntropy, ← he X, ← he Y]
  exact (finiteRelativeEntropy_reindex v hx hy).symm

private theorem extendedRelativeEntropy_restrict_sup {I T : Type} {L : T → Type}
    (e : ∀ t, L t ↪ I) (he : ∀ s : Finset I, ∃ t, ∀ j ∈ s, j ∈ Set.range (e t))
    {X Y : Matrix I I ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    extendedRelativeEntropyNats X Y = ⨆ t, extendedRelativeEntropyNats (X.submatrix (e t) (e t))
      (Y.submatrix (e t) (e t)) := by
  classical
  have heq (A B : Matrix I I ℂ) : extendedRelativeEntropyNats A B = ⨆ s, coordEntropy s A B := rfl
  rw [heq]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    obtain ⟨t, ht⟩ := he s
    obtain ⟨u, _, hu⟩ := (Finset.subset_set_image_iff (s := Set.univ) (t := s) (f := e t)).mp (by
      rw [Set.image_univ]; exact fun j hj => ht j hj)
    rw [← Finset.map_eq_image] at hu
    rw [← hu, ← coordEntropy_submatrix_eq (e t) u hX hY]
    exact (le_iSup (fun u => coordEntropy u (X.submatrix (e t) (e t)) (Y.submatrix (e t) (e t))) u).trans
      (le_iSup (fun t => extendedRelativeEntropyNats (X.submatrix (e t) (e t)) (Y.submatrix (e t) (e t))) t)
  · refine iSup_le fun t => iSup_le fun s => ?_
    change coordEntropy s (X.submatrix (e t) (e t)) (Y.submatrix (e t) (e t)) ≤ _
    rw [coordEntropy_submatrix_eq (e t) s hX hY]
    exact le_iSup (fun s => coordEntropy s X Y) (s.map (e t))

private theorem extendedRelativeEntropy_rightSup {I J : Type} {X Y : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    extendedRelativeEntropyNats X Y =
      ⨆ s : Finset J, extendedRelativeEntropyNats (keepRight s X) (keepRight s Y) := by
  have H (s : Finset (I × J)) : ∃ t : Finset J, ∀ j ∈ s, j ∈ Set.range
      ((Function.Embedding.refl I).prodMap (Function.Embedding.subtype (· ∈ t))) := by
    classical
    exact ⟨s.image Prod.snd, fun ⟨i,j⟩ hj => ⟨(i,⟨j,Finset.mem_image_of_mem _ hj⟩),rfl⟩⟩
  exact extendedRelativeEntropy_restrict_sup
    (fun t : Finset J => (Function.Embedding.refl I).prodMap (Function.Embedding.subtype (· ∈ t))) H hX hY

private theorem isometricColumns_kronecker_one {I E A : Type} [Fintype A] [DecidableEq E] [DecidableEq A]
    {V : Matrix I E ℂ} (hV : IsometricColumns V) :
    IsometricColumns (V ⊗ₖ (1 : Matrix A A ℂ)) := by
  intro ⟨a,b⟩ ⟨a',b'⟩
  by_cases hsame : b = b'
  · subst b'
    let f (i : I) : I × A := (i,b)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    have he' : (1 : Matrix (E × A) (E × A) ℂ) (a,b) (a',b) = (1 : Matrix E E ℂ) a a' := by
      simp [Matrix.one_apply]
    rw [he']
    apply (hf.hasSum_iff ?_).mp
    · refine (hV a a').congr_fun fun i => ?_
      change star ((V ⊗ₖ (1 : Matrix A A ℂ)) (i,b) (a,b)) *
        (V ⊗ₖ (1 : Matrix A A ℂ)) (i,b) (a',b) = _
      simp
    · intro ⟨i,j⟩ hj
      have hn : j ≠ b := fun he => hj ⟨i, Prod.ext rfl he.symm⟩
      simp [Matrix.one_apply, hn]
  · have he (i : I × A) : star ((V ⊗ₖ (1 : Matrix A A ℂ)) i (a,b)) *
        (V ⊗ₖ (1 : Matrix A A ℂ)) i (a',b') = 0 := by
      rcases i with ⟨i,j⟩
      by_cases hj : j = b
      · subst j; simp [Matrix.one_apply, hsame]
      · simp [Matrix.one_apply, hj]
    simp only [he]
    have hz : (1 : Matrix (E × A) (E × A) ℂ) (a,b) (a',b') = 0 := by simp [Matrix.one_apply, hsame]
    rw [hz]
    exact hasSum_zero

open QAlgorithms.Papers.Independent.Dependency50.P33 (tensorApply)

private def embedLeft {I E J : Type} [Fintype E] (V : Matrix I E ℂ)
    (X : Matrix (E × J) (E × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  tensorApply (fun M => V * M * Vᴴ) X

private theorem embedLeft_finiteRight {I E J : Type} [Fintype E] [Fintype J] [DecidableEq J]
    (V : Matrix I E ℂ) (X : Matrix (E × J) (E × J) ℂ) :
    embedLeft V X = (V ⊗ₖ (1 : Matrix J J ℂ)) * X * (V ⊗ₖ (1 : Matrix J J ℂ))ᴴ := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  have he (x : E) (y : J) : ((V ⊗ₖ (1 : Matrix J J ℂ)) * X) (a,b) (x,y) =
      ∑ c : E, V a c * X (c,b) (x,y) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]
  let M : Matrix E E ℂ := fun i j => X (i,b) (j,b')
  change (V * M * Vᴴ) a a' = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hM (x : E) : (V * M) a x = ∑ y : E, V a y * X (y,b) (x,b') := Matrix.mul_apply
  simp_rw [he, hM]
  simp [Matrix.one_apply, apply_ite, eq_comm]

private theorem embedLeft_keepRight {I E J : Type} [Fintype E] (V : Matrix I E ℂ)
    (X : Matrix (E × J) (E × J) ℂ) (s : Finset J) :
    keepRight s (embedLeft V X) = embedLeft V (keepRight s X) := rfl

private theorem embedLeft_psd {I E J : Type} [Fintype E] (V : Matrix I E ℂ)
    {X : Matrix (E × J) (E × J) ℂ} (hX : X.PosSemidef) : (embedLeft V X).PosSemidef := by
  apply posSemidef_of_finite_forms
  intro s z
  classical
  let t := s.image Prod.snd
  let e (i : s) : I × t := (i.val.1,⟨i.val.2,Finset.mem_image_of_mem _ i.prop⟩)
  let W := V ⊗ₖ (1 : Matrix t t ℂ)
  have hc : (coordCut s (embedLeft V X)).PosSemidef := by
    change ((keepRight t (embedLeft V X)).submatrix e e).PosSemidef
    rw [embedLeft_keepRight, embedLeft_finiteRight]
    change ((W * keepRight t X * Wᴴ).submatrix e e).PosSemidef
    rw [Matrix.submatrix_mul _ _ e id e Function.bijective_id,
      Matrix.submatrix_mul _ _ e id id Function.bijective_id]
    exact (show (keepRight t X).PosSemidef from hX.submatrix _).mul_mul_conjTranspose_same (W.submatrix e id)
  have h := hc.dotProduct_mulVec_nonneg (fun i => z i.val)
  have he : star (fun x : s => z x.val) ⬝ᵥ (coordCut s (embedLeft V X) *ᵥ fun x => z x.val) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * embedLeft V X i j * z j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, coordCut, Matrix.submatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort s]
    simp only [mul_assoc]
  rw [he] at h
  exact ⟨(Complex.nonneg_iff.mp h).2.symm, (Complex.nonneg_iff.mp h).1⟩

private theorem extendedRelativeEntropy_embedLeft {I E J : Type} [Fintype E] [DecidableEq E]
    {V : Matrix I E ℂ} (hV : IsometricColumns V) {X Y : Matrix (E × J) (E × J) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    extendedRelativeEntropyNats (embedLeft V X) (embedLeft V Y) = extendedRelativeEntropyNats X Y := by
  let f (s : Finset J) := finiteRelativeEntropy (keepRight s X) (keepRight s Y)
  have hm : Monotone f := by
    intro s t hst
    have hcA : (keepRight t X).PosSemidef := hX.submatrix _
    have hcB : (keepRight t Y).PosSemidef := hY.submatrix _
    let e : E × s ↪ E × t := (Function.Embedding.refl E).prodMap
      ⟨fun v => ⟨v.val,hst v.prop⟩, fun _ _ h => Subtype.ext (congrArg (fun z : t => (z : J)) h)⟩
    have heX : (keepRight t X).submatrix e e = keepRight s X := rfl
    have heY : (keepRight t Y).submatrix e e = keepRight s Y := rfl
    have hd := finiteRelativeEntropy_submatrix e hcA hcB
    rw [heX, heY] at hd
    exact hd
  have he (s : Finset J) : extendedRelativeEntropyNats (keepRight s (embedLeft V X))
      (keepRight s (embedLeft V Y)) = f s := by
    simp only [embedLeft_keepRight, embedLeft_finiteRight]
    let W : Matrix (I × s) (E × s) ℂ := V ⊗ₖ (1 : Matrix s s ℂ)
    have hW : IsometricColumns W := isometricColumns_kronecker_one hV
    have hcA : (keepRight s X).PosSemidef := hX.submatrix _
    have hcB : (keepRight s Y).PosSemidef := hY.submatrix _
    exact extendedRelativeEntropy_isometricColumns hW hcA hcB
  calc
    _ = ⨆ s : Finset J, extendedRelativeEntropyNats (keepRight s (embedLeft V X))
        (keepRight s (embedLeft V Y)) := extendedRelativeEntropy_rightSup (embedLeft_psd V hX) (embedLeft_psd V hY)
    _ = ⨆ s, f s := congrArg iSup (funext he)
    _ = _ := tendsto_nhds_unique (tendsto_atTop_iSup hm) (tendsto_rectEntropy hX hY)

private theorem finiteSum_summable {I L A : Type} [AddCommMonoid A] [TopologicalSpace A]
    [ContinuousAdd A] (s : Finset I) {f : I → L → A} (h : ∀ a ∈ s, Summable (f a)) :
    Summable (fun i => ∑ a ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (summable_zero : Summable (fun _ : L => (0 : A)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem embedLeft_apply {I E J : Type} [Fintype E] (V : Matrix I E ℂ)
    (X : Matrix (E × J) (E × J) ℂ) (i j : I) (c d : J) :
    embedLeft V X (i,c) (j,d) = ∑ a : E, ∑ b : E, V i a * X (a,c) (b,d) * star (V j b) := by
  let M : Matrix E E ℂ := fun a b => X (a,c) (b,d)
  change (V * M * Vᴴ) i j = _
  rw [Matrix.mul_apply]
  have he (b : E) : (V * M) i b = ∑ a : E, V i a * X (a,c) (b,d) := Matrix.mul_apply
  simp_rw [he, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem partialTraceFirst_embedLeft {I E J : Type} [Fintype E] [DecidableEq E]
    {V : Matrix I E ℂ} (hV : IsometricColumns V) (X : Matrix (E × J) (E × J) ℂ) :
    partialTraceFirst (embedLeft V X) = partialTraceFirst X := by
  ext c d
  simp only [partialTraceFirst, embedLeft_apply, tsum_fintype]
  have h (a b : E) : HasSum (fun i : I => V i a * X (a,c) (b,d) * star (V i b))
      ((1 : Matrix E E ℂ) b a * X (a,c) (b,d)) := by
    exact ((hV b a).mul_right (X (a,c) (b,d))).congr_fun fun i => by ring
  rw [Summable.tsum_finsetSum (fun a _ => finiteSum_summable _ fun b _ => (h a b).summable)]
  simp_rw [Summable.tsum_finsetSum (fun b _ => (h _ b).summable), (h _ _).tsum_eq]
  simp [Matrix.one_apply, ite_mul]

private theorem partialTraceSecond_embedLeft {I E J : Type} [Fintype E]
    (V : Matrix I E ℂ) {X : Matrix (E × J) (E × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) :
    partialTraceSecond (embedLeft V X) = V * partialTraceSecond X * Vᴴ := by
  ext i j
  have h (a b : E) := ((partialTraceSecond_hasSum hX ht a b).mul_left (V i a)).mul_right (star (V j b))
  calc
    _ = ∑ a : E, ∑ b : E, V i a * partialTraceSecond X a b * star (V j b) := by
      simp only [partialTraceSecond, embedLeft_apply]
      rw [Summable.tsum_finsetSum (fun a _ => finiteSum_summable _ fun b _ => (h a b).summable)]
      simp_rw [Summable.tsum_finsetSum (fun b _ => (h _ b).summable), (h _ _).tsum_eq]
      rfl
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      exact Finset.sum_comm

private theorem norm_column_sq_summable {I E : Type} [DecidableEq E] {V : Matrix I E ℂ}
    (hV : IsometricColumns V) (a : E) : Summable fun i => ‖V i a‖ ^ 2 := by
  have h := ((hV a a).map Complex.reCLM Complex.continuous_re).summable
  convert h using 1
  ext i
  change ‖V i a‖ ^ 2 = (star (V i a) * V i a).re
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem norm_column_pair_summable {I E : Type} [DecidableEq E] {V : Matrix I E ℂ}
    (hV : IsometricColumns V) (a b : E) : Summable fun i => ‖V i a * star (V i b)‖ := by
  refine ((norm_column_sq_summable hV a).add (norm_column_sq_summable hV b)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun i => ?_
  simp only [Pi.add_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖V i a‖ - ‖V i b‖)]

private theorem diag_embedLeft {I E J : Type} [Fintype E] [DecidableEq E] {V : Matrix I E ℂ}
    (hV : IsometricColumns V) {X : Matrix (E × J) (E × J) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun k => (X k k).re) : Summable fun k => (embedLeft V X k k).re := by
  have h (a b : E) : Summable fun p : I × J => (V p.1 a * X (a,p.2) (b,p.2) * star (V p.1 b)).re := by
    have h' := ((norm_column_pair_summable hV a b).mul_norm
      (summable_sliced_norm hX ht ⟨Prod.mk a, Prod.mk_right_injective a⟩
        ⟨Prod.mk b, Prod.mk_right_injective b⟩)).of_norm
    have h'' := (h'.hasSum.map Complex.reCLM Complex.continuous_re).summable
    convert h'' using 1
    ext ⟨i,j⟩
    change (_ : ℂ).re = ((V i a * star (V i b)) * X (a,j) (b,j)).re
    congr 1
    ring
  have ht' (p : I × J) : (embedLeft V X p p).re =
      ∑ a, ∑ b, (V p.1 a * X (a,p.2) (b,p.2) * star (V p.1 b)).re := by
    rcases p with ⟨i,j⟩
    rw [embedLeft_apply]
    simp only [Complex.re_sum]
  simp_rw [ht']
  exact finiteSum_summable Finset.univ fun a _ => finiteSum_summable Finset.univ fun b _ => h a b

private theorem trace_eq_partialTraceFirst {I J : Type} {X : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun i => (X i i).re) :
    operatorTrace X = operatorTrace (partialTraceFirst X) := by
  let e := Equiv.prodComm J I
  have ht' : Summable fun p : J × I => (X (e p) (e p)).re := e.summable_iff.mpr ht
  have hs (j : J) : (partialTraceFirst X j j).re = ∑' i : I, (X (i,j) (i,j)).re := by
    have h : HasSum (fun i : I => X (i,j) (i,j)) (partialTraceFirst X j j) :=
      (summable_sliced hX ht ⟨fun i => (i,j), fun _ _ he => congrArg Prod.fst he⟩
        ⟨fun i => (i,j), fun _ _ he => congrArg Prod.fst he⟩).hasSum
    exact (h.map Complex.reCLM Complex.continuous_re).tsum_eq.symm
  simp only [operatorTrace, hs]
  exact (e.tsum_eq (fun i => (X i i).re)).symm.trans ht'.tsum_prod

private theorem trace_embedLeft {I E J : Type} [Fintype E] [DecidableEq E] {V : Matrix I E ℂ}
    (hV : IsometricColumns V) {X : Matrix (E × J) (E × J) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun k => (X k k).re) : operatorTrace (embedLeft V X) = operatorTrace X := by
  rw [trace_eq_partialTraceFirst (embedLeft_psd V hX) (diag_embedLeft hV hX ht), partialTraceFirst_embedLeft hV,
    ← trace_eq_partialTraceFirst hX ht]

private theorem embedLeft_product {I E J : Type} [Fintype E] (V : Matrix I E ℂ)
    (A : Matrix E E ℂ) (B : Matrix J J ℂ) :
    embedLeft V (productCoeff A B) = productCoeff (V * A * Vᴴ) B := by
  ext ⟨i,c⟩ ⟨j,d⟩
  rw [embedLeft_apply]
  simp only [productCoeff, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem qmi_embedLeft {I E J : Type} [Fintype E] [DecidableEq E] {V : Matrix I E ℂ}
    (hV : IsometricColumns V) {X : Matrix (E × J) (E × J) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun k => (X k k).re) : qmi (embedLeft V X) = qmi X := by
  unfold qmi
  rw [partialTraceSecond_embedLeft V hX ht, partialTraceFirst_embedLeft hV, ← embedLeft_product]
  exact extendedRelativeEntropy_embedLeft hV hX (posSemidef_product_leftMarginal hX (posSemidef_leftMarginal hX ht))

private theorem embedLeft_smul {I E J : Type} [Fintype E] (V : Matrix I E ℂ) (r : ℂ)
    (X : Matrix (E × J) (E × J) ℂ) : embedLeft V (r • X) = r • embedLeft V X := by
  ext ⟨i,c⟩ ⟨j,d⟩
  simp [embedLeft_apply, Finset.mul_sum, mul_left_comm, mul_assoc]

private theorem homogeneousQmi_embedLeft {I E J : Type} [Fintype E] [DecidableEq E] {V : Matrix I E ℂ}
    (hV : IsometricColumns V) {X : Matrix (E × J) (E × J) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun k => (X k k).re) : homogeneousQmi (embedLeft V X) = homogeneousQmi X := by
  unfold homogeneousQmi
  rw [trace_embedLeft hV hX ht]
  let c := operatorTrace X
  by_cases hc : c = 0
  · simp [c, hc]
  have hcx : 0 < c := lt_of_le_of_ne
    (tsum_nonneg fun i => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1) (Ne.symm hc)
  rw [if_neg hc, if_neg hc, ← embedLeft_smul]
  have he : (((c : ℂ)⁻¹) • X : Matrix (E × J) (E × J) ℂ) = (c⁻¹ : ℝ) • X := by
    rw [← Complex.ofReal_inv]; rfl
  rw [he, qmi_embedLeft hV (hX.smul (inv_nonneg.mpr hcx.le))]
  simpa [Complex.real_smul, Complex.mul_re] using ht.mul_left c⁻¹

private theorem countableMarginalAC_embedLeft {I E J K : Type} [Fintype E] (V : Matrix I E ℂ)
    {X : Matrix (E × (J × K)) (E × (J × K)) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun k => (X k k).re) : countableMarginalAC (embedLeft V X) = embedLeft V (countableMarginalAC X) := by
  ext ⟨i,c⟩ ⟨j,d⟩
  simp only [countableMarginalAC, embedLeft_apply]
  have h (a b : E) := ((countableMarginalAC_hasSum hX ht (a,c) (b,d)).mul_left (V i a)).mul_right (star (V j b))
  rw [Summable.tsum_finsetSum (fun a _ => finiteSum_summable _ fun b _ => (h a b).summable)]
  simp_rw [Summable.tsum_finsetSum (fun b _ => (h _ b).summable), (h _ _).tsum_eq]
  rfl

private theorem cmiReal_embedLeft {I E J K : Type} [Fintype E] [DecidableEq E] {V : Matrix I E ℂ}
    (hV : IsometricColumns V) {X : Matrix (E × (J × K)) (E × (J × K)) ℂ} (hX : X.PosSemidef)
    (ht : Summable fun k => (X k k).re) : cmiReal (embedLeft V X) = cmiReal X := by
  unfold cmiReal
  rw [countableMarginalAC_embedLeft V hX ht, homogeneousQmi_embedLeft hV hX ht,
    homogeneousQmi_embedLeft hV (posSemidef_countableMarginalAC hX ht) (diag_countableMarginalAC hX ht).1]

open QAlgorithms.Papers.Independent.Frontier30.P14 (conjugateKernel)

private theorem norm_entry_le_sqrt_diag_mul {I : Type} {X : Matrix I I ℂ}
    (hX : X.PosSemidef) (i j : I) : ‖X i j‖ ≤ Real.sqrt (X i i).re * Real.sqrt (X j j).re := by
  let f : Bool → I := fun b => if b then j else i
  let A := X.submatrix f f
  have hA : A.PosSemidef := hX.submatrix f
  obtain ⟨Z, hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hentry (a b : Bool) : X (f a) (f b) = ∑ k, star (Z k a) * Z k b := by
    change A a b = _
    rw [hZ]
    simp only [Matrix.star_apply, Matrix.mul_apply]
  have hdiag (a : Bool) : (X (f a) (f a)).re = ∑ k, ‖Z k a‖ ^ 2 := by
    rw [hentry, Complex.re_sum]
    congr 1
    funext k
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h₁ : ‖X (f false) (f true)‖ ≤ ∑ k, ‖Z k false‖ * ‖Z k true‖ := by
    rw [hentry]
    simpa only [norm_mul, norm_star] using norm_sum_le Finset.univ (fun k => star (Z k false) * Z k true)
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖Z k false‖) (fun k => ‖Z k true‖)
  rw [← hdiag, ← hdiag] at h₂
  have hreal (i : I) : 0 ≤ (X i i).re := (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1
  have h₃ : 0 ≤ Real.sqrt (X (f false) (f false)).re * Real.sqrt (X (f true) (f true)).re := by positivity
  have h₄ : (Real.sqrt (X (f false) (f false)).re * Real.sqrt (X (f true) (f true)).re) ^ 2 =
      (X (f false) (f false)).re * (X (f true) (f true)).re := by
    rw [mul_pow, Real.sq_sqrt (hreal _), Real.sq_sqrt (hreal _)]
  have h₅ : (∑ k, ‖Z k false‖ * ‖Z k true‖) ≤
      Real.sqrt (X (f false) (f false)).re * Real.sqrt (X (f true) (f true)).re := by
    rw [← h₄] at h₂
    exact le_of_pow_le_pow_left₀ two_ne_zero h₃ h₂
  simpa [f] using h₁.trans h₅

private theorem weighted_norm_summable {I J : Type} {X : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re)
    {u : I → ℂ} (hu : Summable fun i => ‖u i‖ ^ 2) (c : J) :
    Summable fun i => ‖u i‖ * Real.sqrt (X (i,c) (i,c)).re := by
  have htc := ht.comp_injective (fun _ _ h => congrArg Prod.fst h : Function.Injective fun i : I => (i,c))
  refine (hu.add htc).of_nonneg_of_le (fun _ => by positivity) fun i => ?_
  have hdiag : 0 ≤ (X (i,c) (i,c)).re := (Complex.nonneg_iff.mp (hX.diag_nonneg (i := (i,c)))).1
  exact (show ‖u i‖ * Real.sqrt (X (i,c) (i,c)).re ≤ ‖u i‖ ^ 2 + (X (i,c) (i,c)).re from by
    nlinarith [Real.sq_sqrt hdiag, sq_nonneg (‖u i‖ - Real.sqrt (X (i,c) (i,c)).re)])

private theorem conjugation_terms_summable {I J : Type} {X : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) {u v : I → ℂ}
    (hu : Summable fun i => ‖u i‖ ^ 2) (hv : Summable fun i => ‖v i‖ ^ 2) (c d : J) :
    Summable fun p : I × I => u p.1 * X (p.1,c) (p.2,d) * star (v p.2) := by
  apply Summable.of_norm
  refine ((weighted_norm_summable hX ht hu c).mul_of_nonneg (weighted_norm_summable hX ht hv d)
    (fun _ => by positivity) (fun _ => by positivity)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro ⟨a,b⟩
  simp only [norm_mul, norm_star]
  calc
    _ ≤ ‖u a‖ * (Real.sqrt (X (a,c) (a,c)).re * Real.sqrt (X (b,d) (b,d)).re) * ‖v b‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_entry_le_sqrt_diag_mul hX _ _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem tendsto_finset_square {I : Type} :
    Tendsto (fun s : Finset I => s ×ˢ s) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_ge_atTop (t.image Prod.fst ∪ t.image Prod.snd)] with s hs p hp
  exact Finset.mem_product.mpr ⟨hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
    hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩

private def conjugateLeft {I L J : Type} (W : Matrix L I ℂ)
    (X : Matrix (I × J) (I × J) ℂ) : Matrix (L × J) (L × J) ℂ :=
  tensorApply (conjugateKernel W) X

private def conjugateLeftCut {I L J : Type} (W : Matrix L I ℂ) (s : Finset I)
    (X : Matrix (I × J) (I × J) ℂ) : Matrix (L × J) (L × J) ℂ :=
  embedLeft (W.submatrix id (Subtype.val : s → I)) (leftBranch (Subtype.val : s → I) X)

private theorem tendsto_conjugateLeftCut {I L J : Type} (W : Matrix L I ℂ)
    (hW : ∀ i : L, Summable fun k => ‖W i k‖ ^ 2) {X : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) (p q : L × J) :
    Tendsto (fun s : Finset I => conjugateLeftCut W s X p q) atTop (𝓝 (conjugateLeft W X p q)) := by
  let f (a : I × I) := W p.1 a.1 * X (a.1,p.2) (a.2,q.2) * star (W q.1 a.2)
  have hf : Summable f := conjugation_terms_summable hX ht (hW p.1) (hW q.1) p.2 q.2
  have hsum : (∑' a, f a) = conjugateLeft W X p q := by
    rw [hf.tsum_prod]
    simp only [f, conjugateLeft, tensorApply, conjugateKernel, mul_assoc, tsum_mul_left]
  rw [← hsum]
  have h : Tendsto (fun s : Finset (I × I) => ∑ a ∈ s, f a) atTop (𝓝 (∑' a, f a)) := hf.hasSum
  refine (h.comp tendsto_finset_square).congr fun s => ?_
  simp only [Function.comp_apply, Finset.sum_product]
  have he : conjugateLeftCut W s X p q =
      ∑ a : s, ∑ b : s, W p.1 a.val * X (a.val,p.2) (b.val,q.2) * star (W q.1 b.val) := by
    rcases p with ⟨i,c⟩
    rcases q with ⟨j,d⟩
    exact embedLeft_apply (W.submatrix id (Subtype.val : s → I)) (leftBranch Subtype.val X) i j c d
  rw [he]
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (Finset.sum_coe_sort s (fun b => f (a.val,b))).symm

private theorem conjugateLeft_psd {I L J : Type} (W : Matrix L I ℂ)
    (hW : ∀ i : L, Summable fun k => ‖W i k‖ ^ 2) {X : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) : (conjugateLeft W X).PosSemidef :=
  posSemidef_of_entrywise_tendsto (tendsto_conjugateLeftCut W hW hX ht)
    (.of_forall fun s => embedLeft_psd (W.submatrix id (Subtype.val : s → I))
      (show (leftBranch (Subtype.val : s → I) X).PosSemidef from hX.submatrix _))

private theorem conjugateLeft_mix {I L J : Type} (W : Matrix L I ℂ)
    (hW : ∀ i : L, Summable fun k => ‖W i k‖ ^ 2) {X Y : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (htX : Summable fun k => (X k k).re)
    (htY : Summable fun k => (Y k k).re) {p : ℝ} (hp : 0 ≤ p) (hpone : p ≤ 1) :
    conjugateLeft W (p • X + (1-p) • Y) = p • conjugateLeft W X + (1-p) • conjugateLeft W Y := by
  ext ⟨i,c⟩ ⟨j,d⟩
  have hZ := (hX.smul hp).add (hY.smul (sub_nonneg.mpr hpone))
  have h := tendsto_conjugateLeftCut W hW hZ (diag_mixture htX htY p) (i,c) (j,d)
  have hx := tendsto_conjugateLeftCut W hW hX htX (i,c) (j,d)
  have hy := tendsto_conjugateLeftCut W hW hY htY (i,c) (j,d)
  refine tendsto_nhds_unique h (((hx.const_mul (p : ℂ)).add (hy.const_mul ((1-p : ℝ) : ℂ))).congr fun s => ?_)
  simp [conjugateLeftCut, embedLeft_apply, leftBranch, Complex.real_smul, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm, mul_assoc]

private theorem trace_contraction {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (W : Matrix E I ℂ) (hW : Wᴴ * W ≤ 1) {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    (W * X * Wᴴ).trace.re ≤ X.trace.re := by
  have h := trace_mul_re_nonneg hX (Matrix.le_iff.mp hW)
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, sub_nonneg] at h
  rw [Matrix.trace_mul_comm (W * X) Wᴴ, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Wᴴ * W) X]
  exact h

private theorem contraction_kronecker_one {I E J : Type} [Fintype I] [Fintype E] [Fintype J]
    [DecidableEq I] [DecidableEq J] (W : Matrix E I ℂ) (hW : Wᴴ * W ≤ 1) :
    (W ⊗ₖ (1 : Matrix J J ℂ))ᴴ * (W ⊗ₖ (1 : Matrix J J ℂ)) ≤ 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  apply Matrix.le_iff.mpr
  have he : (1 : Matrix (I × J) (I × J) ℂ) - (Wᴴ * W) ⊗ₖ (1 : Matrix J J ℂ) =
      (1 - Wᴴ * W) ⊗ₖ (1 : Matrix J J ℂ) := by
    rw [← Matrix.one_kronecker_one]
    ext ⟨i,j⟩ ⟨k,l⟩
    exact (sub_mul _ _ _).symm
  rw [he]
  exact (Matrix.le_iff.mp hW).kronecker Matrix.PosSemidef.one

private theorem conjugateLeft_trace_bound {I L J : Type} [Fintype L] [DecidableEq L] (W : Matrix L I ℂ)
    (hW : ∀ i : L, Summable fun k => ‖W i k‖ ^ 2)
    (hK : ∀ s : Finset I, (W.submatrix id (Subtype.val : s → I))ᴴ *
      W.submatrix id (Subtype.val : s → I) ≤ (1 : Matrix s s ℂ))
    {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) :
    (Summable fun k => (conjugateLeft W X k k).re) ∧ operatorTrace (conjugateLeft W X) ≤ operatorTrace X := by
  let Y := conjugateLeft W X
  have hY : Y.PosSemidef := conjugateLeft_psd W hW hX ht
  have bound (t : Finset J) : (keepRight t Y).trace.re ≤ operatorTrace X := by
    have hlim : Tendsto (fun s : Finset I => keepRight t (conjugateLeftCut W s X)) atTop (𝓝 (keepRight t Y)) := by
      apply tendsto_matrix_of_entries
      intro a b
      exact tendsto_conjugateLeftCut W hW hX ht (a.1,a.2.val) (b.1,b.2.val)
    refine le_of_tendsto (continuous_trace_re.continuousAt.tendsto.comp hlim) (.of_forall fun s => ?_)
    let Ws := W.submatrix id (Subtype.val : s → I)
    let e := (Function.Embedding.subtype (· ∈ s)).prodMap (Function.Embedding.subtype (· ∈ t))
    let A := X.submatrix e e
    have ha : A.PosSemidef := hX.submatrix e
    change (keepRight t (embedLeft Ws (leftBranch Subtype.val X))).trace.re ≤ _
    rw [embedLeft_keepRight, embedLeft_finiteRight]
    change (((Ws ⊗ₖ (1 : Matrix t t ℂ)) * A) * (Ws ⊗ₖ (1 : Matrix t t ℂ))ᴴ).trace.re ≤ _
    exact (trace_contraction _ (contraction_kronecker_one Ws (hK s)) ha).trans
      ((operatorTrace_finite A) ▸ trace_submatrix_le hX ht e)
  have hnonneg (k : L × J) : 0 ≤ (Y k k).re := (Complex.nonneg_iff.mp (hY.diag_nonneg (i := k))).1
  have hsum (s : Finset (L × J)) : (∑ k ∈ s, (Y k k).re) ≤ operatorTrace X := by
    classical
    let t := s.image Prod.snd
    have ht : s ⊆ Finset.univ ×ˢ t := fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    have he : (∑ k ∈ (Finset.univ : Finset L) ×ˢ t, (Y k k).re) = (keepRight t Y).trace.re := by
      rw [← Finset.sum_coe_sort]
      simp only [Matrix.trace, Complex.re_sum]
      exact (Fintype.sum_equiv (rectangleEquiv t) _ _ fun _ => rfl).symm
    exact (Finset.sum_le_sum_of_subset_of_nonneg ht (fun k _ _ => hnonneg k)).trans (he.trans_le (bound t))
  have hsum' := summable_of_sum_le hnonneg hsum
  exact ⟨hsum', hsum'.tsum_le_of_sum_le hsum⟩

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Renew46.P08 (FiniteProjection qcmi)

private def columns {I E : Type} (v : E → Hilbert I) : Matrix I E ℂ := fun i a => v a i

private theorem columns_isometric {I E : Type} [DecidableEq E] {v : E → Hilbert I}
    (hv : Orthonormal ℂ v) : IsometricColumns (columns v) := by
  intro a b
  have h := lp.hasSum_inner (𝕜 := ℂ) (v a) (v b)
  rw [orthonormal_iff_ite.mp hv a b] at h
  refine (show HasSum _ ((1 : Matrix E E ℂ) a b) from by simpa only [Matrix.one_apply] using h).congr_fun fun i => ?_
  simp [columns, RCLike.inner_apply, Complex.star_def, mul_comm]

private def familyKernel {I E : Type} [Fintype E] (v : E → Hilbert I) : Matrix I I ℂ :=
  columns v * (columns v)ᴴ

private theorem familyKernel_rows_sq {I E : Type} [Fintype E] [DecidableEq E]
    {v : E → Hilbert I} (hv : Orthonormal ℂ v) (i : I) :
    Summable fun k => ‖familyKernel v i k‖ ^ 2 := by
  let V := columns v
  have hV := columns_isometric hv
  have h (a : E) : Summable fun k => ‖V i a * star (V k a)‖ ^ 2 := by
    simpa only [norm_mul, norm_star, mul_pow] using (norm_column_sq_summable hV a).mul_left (‖V i a‖ ^ 2)
  have hs := (finiteSum_summable Finset.univ fun a _ => h a).mul_left (Fintype.card E : ℝ)
  exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => norm_sum_sq_le (fun a => V i a * star (V k a)))

private theorem adjoint_columns_rows_sq {I E : Type} [DecidableEq E] {v : E → Hilbert I}
    (hv : Orthonormal ℂ v) : ∀ a : E, Summable fun k => ‖(columns v)ᴴ a k‖ ^ 2 := by
  intro a
  simpa only [Matrix.conjTranspose_apply, norm_star] using norm_column_sq_summable (columns_isometric hv) a

private theorem adjoint_columns_contraction {I E : Type} [Fintype E] [DecidableEq E]
    {v : E → Hilbert I} (hv : Orthonormal ℂ v) (s : Finset I) :
    (((columns v)ᴴ).submatrix id (Subtype.val : s → I))ᴴ *
      ((columns v)ᴴ).submatrix id (Subtype.val : s → I) ≤ (1 : Matrix s s ℂ) := by
  change (cutRows (columns v) s)ᴴᴴ * (cutRows (columns v) s)ᴴ ≤ 1
  apply contraction_of_norm_le_one
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_le_one_of_contraction _ (isometricColumns_gram_le (columns_isometric hv) s)

private theorem family_projection_factor {I E J : Type} [Fintype E] [DecidableEq E]
    {v : E → Hilbert I} (hv : Orthonormal ℂ v) {X : Matrix (I × J) (I × J) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) :
    conjugateLeft (familyKernel v) X = embedLeft (columns v) (conjugateLeft (columns v)ᴴ X) := by
  let V := columns v
  let Y := conjugateLeft Vᴴ X
  ext ⟨i,c⟩ ⟨j,d⟩
  have hK := tendsto_conjugateLeftCut _ (familyKernel_rows_sq hv) hX ht (i,c) (j,d)
  have hY := tendsto_matrix_of_entries (L := Finset I) (M := (fun a b => Y (a,c) (b,d) : Matrix E E ℂ))
    (fun a b => tendsto_conjugateLeftCut Vᴴ (adjoint_columns_rows_sq hv) hX ht (a,c) (b,d))
  have hcont : Continuous (fun M : Matrix E E ℂ => (V * M * Vᴴ) i j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  refine tendsto_nhds_unique hK (hcont.continuousAt.tendsto.comp hY |>.congr fun s => ?_)
  let A : Matrix s s ℂ := fun a b => X (a.val,c) (b.val,d)
  let W := cutRows V s
  change (V * (Wᴴ * A * Wᴴᴴ) * Vᴴ) i j = _
  have hWs : (familyKernel v).submatrix id (Subtype.val : s → I) = V * Wᴴ := rfl
  change (V * (Wᴴ * A * Wᴴᴴ) * Vᴴ) i j =
    (((familyKernel v).submatrix id (Subtype.val : s → I)) * A *
      ((familyKernel v).submatrix id (Subtype.val : s → I))ᴴ) i j
  rw [hWs, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private def familyValue {I E J K : Type} [Fintype E] (v : E → Hilbert I)
    (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (cmiReal (conjugateLeft (familyKernel v) X))

private theorem familyValue_normalForm {I E J K : Type} [Fintype E] [DecidableEq E] {v : E → Hilbert I}
    (hv : Orthonormal ℂ v) {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) :
    familyValue v X = ENNReal.ofReal (cmiReal (conjugateLeft (columns v)ᴴ X)) := by
  unfold familyValue
  rw [family_projection_factor hv hX ht]
  have hp := conjugateLeft_psd (columns v)ᴴ (adjoint_columns_rows_sq hv) hX ht
  have hT := (conjugateLeft_trace_bound (columns v)ᴴ (adjoint_columns_rows_sq hv)
    (adjoint_columns_contraction hv) hX ht).1
  rw [cmiReal_embedLeft (columns_isometric hv) hp hT]

private theorem familyValue_empty {I E J K : Type} [Fintype E] [IsEmpty E] (v : E → Hilbert I)
    (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) : familyValue v X = 0 := by
  have he : familyKernel v = 0 := by ext i j; simp [familyKernel, Matrix.mul_apply]
  have h0 : conjugateLeft (0 : Matrix I I ℂ) X = 0 := by
    ext i j; simp [conjugateLeft, tensorApply, QAlgorithms.Papers.Independent.Frontier30.P14.conjugateKernel]
  have hm0 : countableMarginalAC (0 : Matrix (I × (J × K)) (I × (J × K)) ℂ) = 0 := by
    ext i j; simp [countableMarginalAC]
  simp [familyValue, cmiReal, he, h0, hm0, homogeneousQmi, operatorTrace]

private theorem familyValue_mono {I E L J K : Type} [Fintype E] [Fintype L] [DecidableEq E] [DecidableEq L]
    {v : E → Hilbert I} {w : L → Hilbert I} (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (e : E ↪ L) (he : ∀ a, w (e a) = v a) {X : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (ht : Summable fun k => (X k k).re) : familyValue v X ≤ familyValue w X := by
  cases isEmpty_or_nonempty E with
  | inl hE => simp [familyValue_empty]
  | inr hE =>
    let _ : Nonempty L := ⟨e (Classical.choice hE)⟩
    rw [familyValue_normalForm hv hX ht, familyValue_normalForm hw hX ht]
    apply ENNReal.ofReal_le_ofReal
    let Y := conjugateLeft (columns w)ᴴ X
    have hY : Y.PosSemidef := conjugateLeft_psd _ (adjoint_columns_rows_sq hw) hX ht
    have htY := (conjugateLeft_trace_bound (columns w)ᴴ (adjoint_columns_rows_sq hw)
      (adjoint_columns_contraction hw) hX ht).1
    have he' : (columns v)ᴴ = ((columns w)ᴴ).submatrix e id := by
      ext a b; simp [columns, he]
    rw [he']
    exact cmiReal_leftBranch hY htY e

private theorem familyValue_mixing {I E J K : Type} [Fintype E] [DecidableEq E] {v : E → Hilbert I}
    (hv : Orthonormal ℂ v) {X Y : Matrix (I × (J × K)) (I × (J × K)) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (htX : Summable fun k => (X k k).re)
    (htY : Summable fun k => (Y k k).re) (hmX : operatorTrace X ≤ 1) (hmY : operatorTrace Y ≤ 1)
    (p : ℝ) (hp : 0 < p) (hpone : p < 1) :
    ENNReal.ofReal p * familyValue v X + ENNReal.ofReal (1 - p) * familyValue v Y ≤
      familyValue v (p • X + (1-p) • Y) + ENNReal.ofReal (Real.binEntropy p) := by
  cases isEmpty_or_nonempty E with
  | inl hE => simp [familyValue_empty]
  | inr hE =>
    let W := (columns v)ᴴ
    let A := conjugateLeft W X
    let B := conjugateLeft W Y
    have ha : A.PosSemidef := conjugateLeft_psd W (adjoint_columns_rows_sq hv) hX htX
    have hb : B.PosSemidef := conjugateLeft_psd W (adjoint_columns_rows_sq hv) hY htY
    have hta := conjugateLeft_trace_bound W (adjoint_columns_rows_sq hv) (adjoint_columns_contraction hv) hX htX
    have htb := conjugateLeft_trace_bound W (adjoint_columns_rows_sq hv) (adjoint_columns_contraction hv) hY htY
    have hz := (hX.smul hp.le).add (hY.smul (sub_nonneg.mpr hpone.le))
    have hn := cmiReal_nonneg ((ha.smul hp.le).add (hb.smul (sub_nonneg.mpr hpone.le))) (diag_mixture hta.1 htb.1 p)
    have ha' := cmiReal_nonneg ha hta.1
    have hb' := cmiReal_nonneg hb htb.1
    have hbin := Real.binEntropy_nonneg hp.le hpone.le
    rw [familyValue_normalForm hv hX htX, familyValue_normalForm hv hY htY,
      familyValue_normalForm hv hz (diag_mixture htX htY p), conjugateLeft_mix W (adjoint_columns_rows_sq hv) hX hY htX htY hp.le hpone.le]
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hpone.le),
      ← ENNReal.ofReal_add (mul_nonneg hp.le ha') (mul_nonneg (sub_nonneg.mpr hpone.le) hb'),
      ← ENNReal.ofReal_add hn hbin]
    exact ENNReal.ofReal_le_ofReal (cmiReal_mixing ha hb hta.1 htb.1 (hta.2.trans hmX) (htb.2.trans hmY) p hp hpone)

private theorem kernel_of_subspace_basis {I E : Type} [Fintype E]
    (S : Submodule ℂ (Hilbert I)) [S.HasOrthogonalProjection] (b : OrthonormalBasis E ℂ S) (i j : I) :
    familyKernel (fun a => (b a : Hilbert I)) i j = (S.orthogonalProjectionOnto (lp.single 2 j (1 : ℂ)) : Hilbert I) i := by
  have h := congrArg (fun x : S => (x : Hilbert I) i)
    (b.orthogonalProjectionOnto_apply_eq_sum (lp.single 2 j (1 : ℂ)))
  rw [h]
  simp only [familyKernel, Matrix.mul_apply, Matrix.conjTranspose_apply, columns,
    Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, lp.inner_single_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [RCLike.inner_apply', Complex.star_def, mul_comm]

private theorem familyKernel_reindex {I E L : Type} [Fintype E] [Fintype L]
    (v : E → Hilbert I) (e : L ≃ E) : familyKernel (v ∘ e) = familyKernel v := by
  ext i j
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem projection_basis_extension {I E : Type} [Fintype E] [DecidableEq E]
    (S : Submodule ℂ (Hilbert I)) [FiniteDimensional ℂ S] {v : E → Hilbert I}
    (hv : Orthonormal ℂ v) (hS : ∀ i, v i ∈ S) :
    ∃ (T : Finset S) (b : OrthonormalBasis T ℂ S) (e : E ↪ T), ∀ a, (b (e a) : Hilbert I) = v a := by
  classical
  let u (a : E) : S := ⟨v a, hS a⟩
  have hu : Orthonormal ℂ u := by
    apply orthonormal_iff_ite.mpr
    intro a b
    exact orthonormal_iff_ite.mp hv a b
  let s := Finset.univ.image u
  let g : E → s := fun a => ⟨u a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hg_inj : Function.Injective g := fun a b h => hu.linearIndependent.injective (congrArg Subtype.val h)
  have hg_surj : Function.Surjective g := by
    intro ⟨x,hx⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    exact ⟨a,Subtype.ext ha⟩
  let f := Equiv.ofBijective g ⟨hg_inj,hg_surj⟩
  have hs : Orthonormal ℂ ((↑) : s → S) := by
    have he (i : s) : u (f.symm i) = i.val := congrArg Subtype.val (f.apply_symm_apply i)
    have hf : (u ∘ f.symm) = (Subtype.val : s → S) := funext he
    rw [← hf]
    exact hu.comp f.symm f.symm.injective
  obtain ⟨T,b,hst,hb⟩ := hs.exists_orthonormalBasis_extension
  let e : E ↪ T := ⟨fun a => ⟨u a,hst (g a).prop⟩, fun _ _ h =>
    hu.linearIndependent.injective (congrArg (fun x : T => x.val) h)⟩
  refine ⟨T,b,e,fun a => ?_⟩
  exact congrArg (fun x : S => (x : Hilbert I)) (congrFun hb (e a))

private theorem orthonormal_coe_basis {I E : Type} [Fintype E]
    (S : Submodule ℂ (Hilbert I)) (b : OrthonormalBasis E ℂ S) :
    Orthonormal ℂ (fun a => (b a : Hilbert I)) := by
  classical
  exact orthonormal_iff_ite.mpr fun i j => orthonormal_iff_ite.mp b.orthonormal i j

private theorem familyValue_common {I J K : Type} (P Q : FiniteProjection I)
    {X Y : Matrix (I × (J × K)) (I × (J × K)) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Summable fun k => (X k k).re) (htY : Summable fun k => (Y k k).re) :
    ∃ R : FiniteProjection I, familyValue P.vector X ≤ familyValue R.vector X ∧
      familyValue Q.vector Y ≤ familyValue R.vector Y := by
  classical
  let f : Fin P.rank ⊕ Fin Q.rank → Hilbert I := Sum.elim P.vector Q.vector
  let S := Submodule.span ℂ (Set.range f)
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  obtain ⟨T, b, e, hb⟩ := projection_basis_extension S P.orthonormal
    (fun i => Submodule.subset_span ⟨Sum.inl i,rfl⟩)
  obtain ⟨U, c, e', hc⟩ := projection_basis_extension S Q.orthonormal
    (fun i => Submodule.subset_span ⟨Sum.inr i,rfl⟩)
  let v (i : T) := (b i : Hilbert I)
  let w (i : U) := (c i : Hilbert I)
  have hv := orthonormal_coe_basis S b
  have hw := orthonormal_coe_basis S c
  let E := Fintype.equivFin T
  let R : FiniteProjection I := ⟨Fintype.card T, v ∘ E.symm, hv.comp E.symm E.symm.injective⟩
  have hR : familyKernel R.vector = familyKernel v := familyKernel_reindex v E.symm
  have hwv : familyKernel w = familyKernel v := by
    ext i j
    rw [kernel_of_subspace_basis S c, kernel_of_subspace_basis S b]
  have hPX := familyValue_mono P.orthonormal hv e hb hX htX
  have hQY := familyValue_mono Q.orthonormal hw e' hc hY htY
  refine ⟨R, ?_, ?_⟩
  · simpa only [familyValue, hR] using hPX
  · change familyValue Q.vector Y ≤ familyValue w Y at hQY
    unfold familyValue at hQY ⊢
    rwa [hR, ← hwv]

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P01 (convexOperatorMixture)

private theorem qcmi_familyValue {I J K : Type}
    (X : Matrix (I × (J × K)) (I × (J × K)) ℂ) :
    qcmi X = ⨆ P : FiniteProjection I, familyValue P.vector X := rfl

theorem mixingCore {I J K : Type} (rho sigma : State (I × (J × K)))
    (p : ℝ) (hp : 0 < p) (hpone : p < 1) :
    ENNReal.ofReal p * qcmi rho.coefficients + ENNReal.ofReal (1-p) * qcmi sigma.coefficients ≤
      qcmi (convexOperatorMixture p rho.coefficients sigma.coefficients) + ENNReal.ofReal (Real.binEntropy p) := by
  let X := rho.coefficients
  let Y := sigma.coefficients
  let Z := p • X + (1-p) • Y
  have hX : X.PosSemidef := posSemidef_of_finite_forms rho.density.2.1
  have hY : Y.PosSemidef := posSemidef_of_finite_forms sigma.density.2.1
  have htX : Summable fun k => (X k k).re := rho.density.2.2.1
  have htY : Summable fun k => (Y k k).re := sigma.density.2.2.1
  have hmX : operatorTrace X ≤ 1 := rho.density.2.2.2.le
  have hmY : operatorTrace Y ≤ 1 := sigma.density.2.2.2.le
  let _ : Nonempty (FiniteProjection I) := ⟨⟨0, fun i => isEmptyElim i, Orthonormal.of_isEmpty _⟩⟩
  change ENNReal.ofReal p * qcmi X + ENNReal.ofReal (1-p) * qcmi Y ≤ qcmi Z + _
  rw [qcmi_familyValue X, qcmi_familyValue Y, qcmi_familyValue Z, ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun P Q => ?_
  obtain ⟨R,hR,hR'⟩ := familyValue_common P Q hX hY htX htY
  refine (add_le_add (mul_le_mul_right hR _) (mul_le_mul_right hR' _)).trans ?_
  exact (familyValue_mixing R.orthonormal hX hY htX htY hmX hmY p hp hpone).trans
    (add_le_add_left (le_iSup (fun R : FiniteProjection I => familyValue R.vector Z) R) _)

end Prove2Me.QcmiMixing

open QAlgorithms.Papers.Independent.Renew46.P08 (qcmi)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P01 (convexOperatorMixture)

/-- Almost-affinity lower bound for binary mixtures of countable quantum states. -/
theorem solution {I J K : Type} [Countable I] [Countable J] [Countable K]
    [Nonempty I] [Nonempty J] [Nonempty K] (rho sigma : State (I × (J × K)))
    (_hrho : qcmi rho.coefficients < ⊤) (_hsigma : qcmi sigma.coefficients < ⊤)
    (p : ℝ) (hp : 0 < p) (hpone : p < 1) :
    ENNReal.ofReal p * qcmi rho.coefficients + ENNReal.ofReal (1-p) * qcmi sigma.coefficients ≤
      qcmi (convexOperatorMixture p rho.coefficients sigma.coefficients) + ENNReal.ofReal (Real.binEntropy p) :=
  Prove2Me.QcmiMixing.mixingCore rho sigma p hp hpone
