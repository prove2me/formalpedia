-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P29.canonical_near_optimal_uniform
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T16:38:09.201847+00:00
-- url     : https://prove2.me/submissions/6124362d-081b-499c-a4bb-d3f67fed4bc5

import Definitions.hex_b9.hex_53.Def_QAlgorithms_Papers_Independent_Next46_P29
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace DecoderBound
variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K] [DecidableEq A] [DecidableEq B] [DecidableEq K]
def rows (F : K → Matrix A B ℂ) (i : A) : Matrix K B ℂ :=
  Matrix.of fun k b => F k i b
omit [Fintype B] [DecidableEq A] [DecidableEq K] in
lemma complete (F : K → Matrix A B ℂ) (h : IsKrausFamily F) :
    (∑ i, (rows F i)ᴴ * rows F i) = 1 := by
  rw [← show ∑ k, (F k)ᴴ * F k = 1 from h]
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,rows,Matrix.of_apply]
  rw [Finset.sum_comm]
lemma contraction (F : K → Matrix A B ℂ) (h : IsKrausFamily F) (i : A) :
    (1 - rows F i * (rows F i)ᴴ).PosSemidef := by
  let V := rows F i
  have hp : (1 - Vᴴ * V).PosSemidef := by
    rw [← complete F h,← Finset.sum_erase_eq_sub (h := Finset.mem_univ i)]
    exact Matrix.posSemidef_sum _ fun j _ => Matrix.posSemidef_conjTranspose_mul_self _
  let W := 1 - V * Vᴴ
  have he : 1 - V * Vᴴ = Wᴴ * W + V * (1 - Vᴴ * V) * Vᴴ := by
    simp only [W,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc]
    abel
  rw [he]
  exact (Matrix.posSemidef_conjTranspose_mul_self W).add (hp.mul_mul_conjTranspose_same V)
omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq K] in
lemma pair (F : K → Matrix A B ℂ) (Y : Matrix B B ℂ) (i j : A) :
    (((rows F i)ᴴ * rows F j)ᴴ * Y).trace = krausApply F Y i j := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,rows,
    Matrix.of_apply,krausApply,Matrix.sum_apply]
lemma normBound (F : K → Matrix A B ℂ) (h : IsKrausFamily F) (i j : A) :
    let P := (rows F i)ᴴ * rows F j
    (Pᴴ * P).trace.re ≤ (krausApply F 1 j j).re := by
  dsimp only
  rw [← pair,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,Matrix.mul_one]
  have ht := (Complex.nonneg_iff.mp
    ((contraction F h i).conjTranspose_mul_mul_same (rows F j)).trace_nonneg).1
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.trace_sub,
    Complex.sub_re,Matrix.mul_assoc] at ht
  simp only [Matrix.mul_assoc]
  exact sub_nonneg.mp ht

omit [DecidableEq B] in
lemma square (P Y : Matrix B B ℂ) (d t : ℝ) :
    d * (2 * t * (Pᴴ * Y).trace.re - d * (Yᴴ * Y).trace.re) ≤ t ^ 2 * (Pᴴ * P).trace.re := by
  have h := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self ((t:ℂ) • P - (d:ℂ) • Y)).trace_nonneg).1
  have e : (Yᴴ * P).trace.re = (Pᴴ * Y).trace.re := by
    rw [← Matrix.conjTranspose_conjTranspose P,← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose]
    simp
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,e] at h
  linarith

lemma test {s : ℕ} (hs : 0 < s) (F : Superop (Fin s) (Fin s))
    (hf : ∀ (c : ℂ) X, F (c • X) = c • F X) :
    (s:ℝ) ^ 2 * QuditFidelity.entanglementFidelity s hs F =
      ∑ j, ∑ i, (F (Matrix.single i j 1) i j).re := by
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let bell := pureDensity (finiteMaxEntangled (Fin s))
  have bellEntry (i j : Fin s × Fin s) : bell i j =
      if i.1=i.2 ∧ j.1=j.2 then (s:ℂ)⁻¹ else 0 := by
    simp [bell,pureDensity,finiteMaxEntangled]
    split_ifs <;> simp_all
    rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    simp
  have blocks (i j : Fin s) :
      (Matrix.of fun x y => bell (i,x) (j,y)) = (s:ℂ)⁻¹ • Matrix.single i j 1 := by
    ext x y; simp [bellEntry,Matrix.single_apply]
  have bt : QuditFidelity.entanglementFidelity s hs F =
      ((∑ j, ∑ i, (s:ℂ)⁻¹ * F ((s:ℂ)⁻¹ • Matrix.single i j 1) i j) : ℂ).re := by
    change (bell * idTensorSuperop F bell).trace.re = _
    simp only [idTensorSuperop,blocks]
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,bellEntry,ite_and,ite_mul]
  rw [bt]
  simp only [Complex.re_sum,Finset.mul_sum,hf, Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show (s:ℂ)⁻¹ = ((s:ℝ)⁻¹ : ℝ) by simp,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  field_simp

/-- The square bound for a scaled adjoint, with no optimal decoder assumed to exist. -/
lemma compare {s : ℕ} (hs : 0 < s) (d : ℕ) (hd : 0 < d)
    (hb : Fintype.card B = d * s)
    (E : Superop (Fin s) B) (R D : Superop B (Fin s))
    (he : ∀ (c : ℂ) X, E (c • X) = c • E X)
    (hr : ∀ (c : ℂ) X, R (c • X) = c • R X)
    (adj : ∀ X Y, (Xᴴ * R Y).trace = (d:ℂ) * ((E X)ᴴ * Y).trace)
    (hD : IsChannel D) :
    QuditFidelity.entanglementFidelity s hs (D ∘ E) ^ 2 ≤
      QuditFidelity.entanglementFidelity s hs (R ∘ E) := by
  let t := QuditFidelity.entanglementFidelity s hs (D ∘ E)
  obtain ⟨m,F,h,f⟩ := hD
  have hdlin (c : ℂ) X : D (c • X) = c • D X := by
    simp [f,krausApply,Finset.smul_sum]
  have tp : (D 1).trace = (d:ℂ) * s := by
    rw [f,krausApply,Matrix.trace_sum]
    simp_rw [Matrix.mul_one]
    have tr (k : Fin m) : (F k * (F k)ᴴ).trace = ((F k)ᴴ * F k).trace := Matrix.trace_mul_comm _ _
    simp_rw [tr]
    rw [← Matrix.trace_sum,show ∑ k, (F k)ᴴ * F k = 1 from h, Matrix.trace_one,hb,Nat.cast_mul]
  have step (j i : Fin s) :
      (d:ℝ) * (2 * t * ((D ∘ E) (Matrix.single i j 1) i j).re -
        ((R ∘ E) (Matrix.single i j 1) i j).re) ≤ t ^ 2 * (D 1 j j).re := by
    let Y := E (Matrix.single i j 1)
    have eq := adj (Matrix.single i j 1) Y
    rw [Matrix.conjTranspose_single,star_one,Matrix.trace_single_mul,one_smul] at eq
    have hh := (square ((rows F i)ᴴ * rows F j) Y d t).trans
      (mul_le_mul_of_nonneg_left (normBound F h i j) (sq_nonneg t))
    rw [pair] at hh
    change (d:ℝ) * (2 * t * (D Y i j).re - (R Y i j).re) ≤ _
    rw [eq,f,f,show (d:ℂ) = ((d:ℝ):ℂ) by simp,Complex.re_ofReal_mul]
    exact hh
  have bd := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => step j i))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at bd
  have mass : ∑ j, (D 1 j j).re = (d:ℝ) * s := by
    rw [← Complex.re_sum]
    change (D 1).trace.re = _
    rw [tp]; simp
  rw [mass,← test hs (D ∘ E) (by intros; simp only [Function.comp_apply,he,hdlin]),
    ← test hs (R ∘ E) (by intros; simp only [Function.comp_apply,he,hr])] at bd
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) * s ^ 2 by positivity)
  unfold t at bd
  linarith only [bd]
end DecoderBound
namespace TokenProof
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
lemma entry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {f : G → Matrix ι κ ℂ}
    (hf : Integrable f mu) (i : ι) (j : κ) :
    (∫ g, f g ∂mu) i j = ∫ g, f g i j ∂mu :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm hf).symm
lemma row (C : CanonicalToken G) (q : Fin C.count) (i j : Fin (C.dim q)) (g : G) :
    tokenOrbit C g ⟨q,i,j⟩ =
      (Real.sqrt ((C.dim q : ℝ) / tokenDimension C) : ℂ) * repMatrix (C.rep q) g i j := by
  classical
  change ((tokenLeft C g) *ᵥ (canonicalKet C)) ⟨q,i,j⟩ = _
  rw [tokenLeft,Matrix.sum_mulVec,Finset.sum_apply,Finset.sum_eq_single q]
  · rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type]
    simp [canonicalKet,mul_comm]
  · intro b _ hb
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Ne.symm hb]
  · simp

lemma cont (C : CanonicalToken G) (U : BasedUnitaryRep G s) :
    Continuous (orbitKraus C U) := by
  apply continuous_matrix
  rintro ⟨⟨q,i,j⟩,x⟩ y
  simp only [orbitKraus,row]
  have h (k : ℕ) (V : BasedUnitaryRep G k) (s t : Fin k) :
      Continuous fun g => repMatrix V g s t :=
    ((Matrix.entryLinearMap ℂ ℂ s t).continuous_of_finiteDimensional).comp V.continuous_matrix
  exact (continuous_const.mul (h _ _ _ _)).mul (h _ _ _ _)
lemma cyc {A B : Type} [Fintype A] [Fintype B] (X : Matrix A A ℂ) (V : Matrix A B ℂ)
    (Y : Matrix B B ℂ) :
    (X * (V * Y * Vᴴ)).trace = (Vᴴ * X * V * Y).trace := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
def pairing {A : Type} [Fintype A] (X : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun Y => (X * Y).trace
    map_add' := by intros; simp [Matrix.mul_add]
    map_smul' := by intros; simp }
lemma glob (C : CanonicalToken G) (U : BasedUnitaryRep G s)
    (X : Matrix (Fin s) (Fin s) ℂ) (Y : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) :
    (X * canonicalRecovery mu C U Y).trace =
      (tokenDimension C:ℂ) * (Y * canonicalEncoding mu C U X).trace := by
  have h := cont C U
  have hf : Integrable (fun g => orbitKraus C U g * X * (orbitKraus C U g)ᴴ) mu :=
    ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun g => (orbitKraus C U g)ᴴ * Y * orbitKraus C U g) mu :=
    ((h.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [canonicalRecovery,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  congr 1
  change (pairing X).toContinuousLinearMap _ = (pairing Y).toContinuousLinearMap (canonicalEncoding mu C U X)
  rw [canonicalEncoding,← (pairing X).toContinuousLinearMap.integral_comp_comm hg,
    ← (pairing Y).toContinuousLinearMap.integral_comp_comm hf]
  apply integral_congr_ae
  filter_upwards with g
  change (X * ((orbitKraus C U g)ᴴ * Y * orbitKraus C U g)).trace =
    (Y * (orbitKraus C U g * X * (orbitKraus C U g)ᴴ)).trace
  rw [cyc,Matrix.trace_mul_comm]
variable (C : CanonicalToken G) (U : BasedUnitaryRep G s)
lemma eint (X : Matrix (Fin s) (Fin s) ℂ) : Integrable
    (fun g => orbitKraus C U g * X * (orbitKraus C U g)ᴴ) mu := by
  have h := cont C U
  exact ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
lemma adjoint (X : Matrix (Fin s) (Fin s) ℂ)
    (Y : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) :
    (Xᴴ * canonicalRecovery mu C U Y).trace =
    (tokenDimension C : ℂ) * ((canonicalEncoding mu C U X)ᴴ * Y).trace := by
  have e : canonicalEncoding mu C U Xᴴ = (canonicalEncoding mu C U X)ᴴ := by
    ext i j
    rw [canonicalEncoding,entry mu (eint mu C U Xᴴ),Matrix.conjTranspose_apply,canonicalEncoding,
      entry mu (eint mu C U X)]
    change _ = conj _
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with g
    change _ = ((orbitKraus C U g * X * (orbitKraus C U g)ᴴ)ᴴ) i j
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [glob,e,Matrix.trace_mul_comm Y]
end TokenProof

attribute [local instance] Classical.decEq Classical.propDecidable

section GeneralResults

variable {G : Type*} [Group G] [TopologicalSpace G] [hTop : IsTopologicalGroup G]
  [hCompact : CompactSpace G] [hT2 : T2Space G] [MeasurableSpace G] [hBorel : BorelSpace G]
  (mu : Measure G) [hHaar : Measure.IsHaarMeasure mu] [hProb : IsProbabilityMeasure mu]

include hTop hCompact hT2 hBorel hHaar hProb

/-- PDF p.8, §III: for the maximally mixed input, the fixed adjoint recovery has
entanglement infidelity at most twice that of every deterministic recovery.
The incompatible unqualified arbitrary-ensemble claim is deferred separately. -/
theorem solution (hLie : HasLieStructure G)
    (C : CanonicalToken G) {s : ℕ} (hs : 0 < s) (U : BasedUnitaryRep G s) :
    ∀ D : Superop (TokenIndex C × Fin s) (Fin s), IsChannel D →
      1 - QuditFidelity.entanglementFidelity s hs (canonicalRecovery mu C U ∘ canonicalEncoding mu C U) ≤
        2 * (1 - QuditFidelity.entanglementFidelity s hs (D ∘ canonicalEncoding mu C U)) := by
  intro D hD
  have : Nonempty (Fin C.count) := ⟨⟨0,C.count_pos⟩⟩
  have hd : 0 < tokenDimension C :=
    Finset.sum_pos (fun q _ => pow_pos (C.dim_pos q) _) Finset.univ_nonempty
  have hb : Fintype.card (TokenIndex C × Fin s) = tokenDimension C * s := by
    simp [TokenIndex,tokenDimension,Fintype.card_sigma,pow_two]
  suffices h : QuditFidelity.entanglementFidelity s hs (D ∘ canonicalEncoding mu C U) ^ 2 ≤
      QuditFidelity.entanglementFidelity s hs (canonicalRecovery mu C U ∘ canonicalEncoding mu C U) by
    linarith only [h, sq_nonneg (1 - QuditFidelity.entanglementFidelity s hs (D ∘ canonicalEncoding mu C U))]
  refine DecoderBound.compare hs _ hd hb _ _ _ ?_ ?_ (TokenProof.adjoint mu C U) hD
  · intro c X
    simp only [canonicalEncoding,Matrix.mul_smul,Matrix.smul_mul,integral_smul]
  · intro c X
    simp only [canonicalRecovery,Matrix.mul_smul,Matrix.smul_mul,integral_smul]
    rw [smul_comm]

end GeneralResults
end
