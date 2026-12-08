-- Prove2me | solution 1 for AgnGaussTomo.trace_dist_pure_reference
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:49:59.770377+00:00
-- url     : https://prove2.me/submissions/1518d5af-dd27-46d8-849b-42357e1fc113

import Mathlib
import Definitions.hex_91.hex_d0.Def_AgnGaussTomo_infid
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33

/-! The operator and positive square-root expansion lemmas are from the published
Gaussian covariance uncertainty proof. They apply to any countable Hilbert basis. -/
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne IsDensity IsTraceClass NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ENNReal InnerProductSpace
namespace PureInfidelity.Fock
noncomputable section

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]

lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Cauchy–Schwarz in `ℓ²`, in absolute form. -/
lemma lp_cs {I : Type} (l r : Hilbert I) :
    Summable (fun u => ‖l u‖ * ‖r u‖) ∧ ∑' u, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
  have hb : ∀ s : Finset I, ∑ u ∈ s, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
    intro s
    calc ∑ u ∈ s, ‖l u‖ * ‖r u‖
        ≤ √(∑ u ∈ s, ‖l u‖ ^ 2) * √(∑ u ∈ s, ‖r u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖l‖ ^ 2) * √(‖r‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le l s)) (Real.sqrt_le_sqrt (lp_sum_sq_le r s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖l‖ * ‖r‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs := summable_of_sum_le (fun _ => by positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-! ### Nuclear operators on `ℓ²` -/

/-- The matrix of a bounded operator. -/
def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- The nuclear expansion of the matrix of a nuclear operator. -/
def expOf {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : NuclearExpansion (matOf A) :=
  ⟨l, r, h.1, fun i j => (isNuc_entry h i j).tsum_eq.symm⟩

/-- A nuclear expansion of the matrix of an operator is a nuclear decomposition of the operator. -/
lemma isNuc_of_exp {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (e : NuclearExpansion (matOf A)) : IsNuc A e.left e.right := by
  have h := nucOp_isNuc e.left e.right e.summable
  have hA : nucOp e.left e.right = A := by
    refine clm_ext fun v u => ?_
    have h1 := (isNuc_entry h u v).tsum_eq
    rw [← e.coefficients u v] at h1
    exact h1.symm
  rwa [hA] at h

/-- The trace of a nuclear operator. -/
lemma isNuc_trace {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : HasSum (fun u => matOf A u u) (∑' k, inner ℂ (r k) (l k)) := by
  set f : ℕ × I → ℂ := fun p => l p.1 p.2 * star (r p.1 p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine (lp_cs (l k) (r k)).1.congr fun u => ?_
      simp [hf]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) h.1
      refine le_trans (le_of_eq ?_) (lp_cs (l k) (r k)).2
      refine tsum_congr fun u => ?_
      simp [hf]
  have h1 : ∀ k, HasSum (fun u => f (k, u)) (inner ℂ (r k) (l k)) := by
    intro k
    have h3 := lp.hasSum_inner (𝕜 := ℂ) (r k) (l k)
    refine h3.congr_fun fun u => ?_
    simp [hf]
  have h2 : ∀ u, HasSum (fun k => f (k, u)) (matOf A u u) := fun u => isNuc_entry h u u
  have h4 : HasSum (fun k => inner ℂ (r k) (l k)) (∑' p, f p) := hfs.hasSum.prod_fiberwise h1
  rw [h4.tsum_eq]
  have h5 : HasSum (fun p : I × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hfs.hasSum
  exact h5.prod_fiberwise h2
end
end PureInfidelity.Fock
section

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass NuclearExpansion)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal ComplexOrder
open Filter Topology

noncomputable section
namespace GaussianUncertainty

/-! ### Elementary consequences of positivity of the finite quadratic forms -/

/-- All finite quadratic forms of `X` are real and non-negative, the diagonal is summable with sum `1`. -/
private structure PsdTr {I : Type} (X : Matrix I I ℂ) : Prop where
  psd : ∀ (s : Finset I) (z : I → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re
  summ : Summable (fun i => (X i i).re)
  tr : ∑' i, (X i i).re = 1

private lemma psd_diag_im {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) :
    (X i i).im = 0 := by
  have h1 := (h.psd {i} (Pi.single i 1)).1
  simpa using h1

private lemma psd_diag_nonneg {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) :
    0 ≤ (X i i).re := by
  have h1 := (h.psd {i} (Pi.single i 1)).2
  simpa using h1

/-- `X` is Hermitian: polarize the reality of the quadratic forms on `{i, j}`. -/
private lemma psd_herm {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    X j i = star (X i j) := by
  by_cases hij : i = j
  · subst hij
    exact (Complex.conj_eq_iff_im.mpr (psd_diag_im h i)).symm
  · have hji : j ≠ i := fun h => hij h.symm
    have hii := psd_diag_im h i
    have hjj := psd_diag_im h j
    have h1 := (h.psd {i, j} (fun k => if k = i then 1 else if k = j then 1 else 0)).1
    have h2 := (h.psd {i, j} (fun k => if k = i then 1 else if k = j then Complex.I else 0)).1
    simp [Finset.sum_pair hij, hji] at h1 h2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith

/-- The two-point Cauchy–Schwarz inequality `|X i j|² ≤ X i i * X j j`. -/
private lemma psd_cs {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    ‖X i j‖ ^ 2 ≤ (X i i).re * (X j j).re := by
  by_cases hij : i = j
  · subst hij
    have him := psd_diag_im h i
    have : ‖X i i‖ ^ 2 = (X i i).re * (X i i).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
      ring
    rw [this]
  · have hji : j ≠ i := fun h => hij h.symm
    have ha := psd_diag_nonneg h i
    have hc := psd_diag_nonneg h j
    have hai := psd_diag_im h i
    have hci := psd_diag_im h j
    have hh := psd_herm h i j
    set a := (X i i).re with ha_def
    set c := (X j j).re with hc_def
    set t := ‖X i j‖ ^ 2 with ht_def
    have ht : 0 ≤ t := by positivity
    -- the quadratic form at `z i = X i j`, `z j = -l`
    have key : ∀ l : ℝ, 0 ≤ t * a - 2 * l * t + l ^ 2 * c := by
      intro l
      have h1 := (h.psd {i, j} (fun k => if k = i then X i j else if k = j then -(l : ℂ) else 0)).2
      rw [Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij] at h1
      simp only [if_true, hji, if_false, hh] at h1
      have e : (star (X i j) * X i i * X i j + star (X i j) * X i j * -(l : ℂ) +
          (star (-(l : ℂ)) * star (X i j) * X i j + star (-(l : ℂ)) * X j j * -(l : ℂ))).re =
          t * a - 2 * l * t + l ^ 2 * c := by
        have e1 : star (X i j) * X i j = ((t : ℝ) : ℂ) := by
          rw [ht_def, Complex.star_def, Complex.conj_mul']
          push_cast
          rfl
        have e2 : X i i = ((a : ℝ) : ℂ) := Complex.ext rfl (by simpa using hai)
        have e3 : X j j = ((c : ℝ) : ℂ) := Complex.ext rfl (by simpa using hci)
        have e4 : star (X i j) * X i i * X i j = ((t * a : ℝ) : ℂ) := by
          rw [mul_right_comm, e1, e2]
          push_cast
          ring
        rw [e4, e1, mul_assoc (star (-(l : ℂ))), e1, e3]
        simp
        ring
      rw [e] at h1
      exact h1
    rcases ha.eq_or_lt with ha0 | hapos
    · -- `a = 0`
      rw [← ha0, zero_mul]
      by_contra hcon
      rw [not_le] at hcon
      have h1 := key (t / (c + 1))
      rw [← ha0] at h1
      have hc1 : 0 < c + 1 := by linarith
      have h2 : t * 0 - 2 * (t / (c + 1)) * t + (t / (c + 1)) ^ 2 * c =
          -(t ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : -(t ^ 2 * (c + 2)) / (c + 1) ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos
        · have : 0 < t ^ 2 * (c + 2) := by positivity
          linarith
        · positivity
      linarith
    · have h1 := key a
      have h2 : t * a - 2 * a * t + a ^ 2 * c = a * (a * c - t) := by ring
      rw [h2] at h1
      have h3 : 0 ≤ a * c - t := by
        by_contra hcon
        rw [not_le] at hcon
        have := mul_neg_of_pos_of_neg hapos hcon
        linarith
      linarith

private lemma diag_sum_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (s : Finset I) :
    ∑ i ∈ s, (X i i).re ≤ 1 := by
  rw [← h.tr]
  exact h.summ.sum_le_tsum s fun i _ => psd_diag_nonneg h i

/-! ### Rows of `X` as vectors of `ℓ²`, and the operator -/

private lemma row_sum_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I)
    (s : Finset I) : ∑ j ∈ s, ‖X i j‖ ^ 2 ≤ (X i i).re := by
  calc ∑ j ∈ s, ‖X i j‖ ^ 2 ≤ ∑ j ∈ s, (X i i).re * (X j j).re :=
        Finset.sum_le_sum fun j _ => psd_cs h i j
    _ = (X i i).re * ∑ j ∈ s, (X j j).re := by rw [Finset.mul_sum]
    _ ≤ (X i i).re * 1 := mul_le_mul_of_nonneg_left (diag_sum_le h s) (psd_diag_nonneg h i)
    _ = (X i i).re := mul_one _

/-- The conjugated `i`-th row of `X`. -/
private def rowVec {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) : Hilbert I :=
  ⟨fun j => star (X i j), memℓp_gen' (C := (X i i).re) fun s => by simpa using row_sum_le h i s⟩

private lemma rowVec_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    rowVec h i j = star (X i j) := rfl

private lemma norm_rowVec_sq_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) :
    ‖rowVec h i‖ ^ 2 ≤ (X i i).re := by
  have h1 := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (rowVec h i)
  have h2 : ‖rowVec h i‖ ^ (2 : ℝ≥0∞).toReal ≤ (X i i).re :=
    hasSum_le_of_sum_le h1 fun s => by
      simpa [rowVec_apply] using row_sum_le h i s
  simpa using h2

/-- `⟨rowᵢ, z⟩ = ∑ⱼ Xᵢⱼ zⱼ`. -/
private lemma hasSum_row {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I)
    (z : Hilbert I) : HasSum (fun j => X i j * z j) (inner ℂ (rowVec h i) z) := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (rowVec h i) z
  have e : (fun j => inner ℂ (rowVec h i j) (z j)) = fun j => X i j * z j := by
    funext j
    rw [RCLike.inner_apply, rowVec_apply, Complex.star_def, starRingEnd_self_apply, mul_comm]
  rwa [e] at h1

/-- `∑_{i ∈ s} |⟨rowᵢ, z⟩|² ≤ ‖z‖²` (Hilbert–Schmidt bound). -/
private lemma coord_bound {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) (s : Finset I) : ∑ i ∈ s, ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h1 : ∀ i, ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ (X i i).re * ‖z‖ ^ 2 := by
    intro i
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (rowVec h i) z
    calc ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ (‖rowVec h i‖ * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ‖rowVec h i‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
      _ ≤ (X i i).re * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_rowVec_sq_le h i) (by positivity)
  calc ∑ i ∈ s, ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ ∑ i ∈ s, (X i i).re * ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ i ∈ s, (X i i).re) * ‖z‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (diag_sum_le h s) (by positivity)
    _ = ‖z‖ ^ 2 := one_mul _

/-- The operator of `X` on `ℓ²`, coordinatewise `(A z)ᵢ = ∑ⱼ Xᵢⱼ zⱼ`. -/
private def opFun {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (z : Hilbert I) :
    Hilbert I :=
  ⟨fun i => inner ℂ (rowVec h i) z, memℓp_gen' (C := ‖z‖ ^ 2) fun s => by simpa using coord_bound h z s⟩

private lemma opFun_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) (i : I) : opFun h z i = inner ℂ (rowVec h i) z := rfl

private lemma norm_opFun_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) : ‖opFun h z‖ ≤ ‖z‖ := by
  refine lp.norm_le_of_forall_sum_le (p := (2 : ℝ≥0∞)) (by norm_num) (norm_nonneg z) fun s => ?_
  simpa [opFun_apply] using coord_bound h z s

private def opLin {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) :
    Hilbert I →ₗ[ℂ] Hilbert I where
  toFun := opFun h
  map_add' x y := by
    ext i
    simp [opFun_apply]
  map_smul' a x := by
    ext i
    simp [opFun_apply]

private def opCLM {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) :
    Hilbert I →L[ℂ] Hilbert I :=
  (opLin h).mkContinuous 1 fun z => by
    rw [one_mul]
    exact norm_opFun_le h z

private lemma opCLM_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) (i : I) : opCLM h z i = inner ℂ (rowVec h i) z := rfl

private lemma opCLM_entry {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    inner ℂ (lp.single 2 i (1 : ℂ) : Hilbert I) (opCLM h (lp.single 2 j (1 : ℂ))) = X i j := by
  rw [lp.inner_single_left, opCLM_apply, lp.inner_single_right, rowVec_apply]
  simp

/-! ### Positivity -/

/-- The vector with coordinates `g i` for `i ∈ s` and `0` elsewhere. -/
private def finVec {I : Type} [DecidableEq I] (s : Finset I) (g : I → ℂ) : Hilbert I :=
  ∑ i ∈ s, lp.single 2 i (g i)

private lemma finVec_apply {I : Type} [DecidableEq I] (s : Finset I) (g : I → ℂ) (j : I) :
    finVec s g j = if j ∈ s then g j else 0 := by
  unfold finVec
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  exact Finset.sum_pi_single j (fun i => g i) s

private lemma opCLM_finVec_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (s : Finset I) (g : I → ℂ) (i : I) : opCLM h (finVec s g) i = ∑ j ∈ s, X i j * g j := by
  have h1 := hasSum_row h i (finVec s g)
  have h2 : HasSum (fun j => X i j * finVec s g j) (∑ j ∈ s, X i j * finVec s g j) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by simp [finVec_apply, hj]
  rw [opCLM_apply, h1.unique h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [finVec_apply, hj]

/-- On finitely supported vectors `⟨A v, v⟩` is the (conjugated) quadratic form of `X`. -/
private lemma inner_opCLM_finVec {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (s : Finset I) (g : I → ℂ) :
    inner ℂ (opCLM h (finVec s g)) (finVec s g) =
      star (∑ i ∈ s, ∑ j ∈ s, star (g i) * X i j * g j) := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (opCLM h (finVec s g)) (finVec s g)
  have h2 : HasSum (fun i => inner ℂ (opCLM h (finVec s g) i) (finVec s g i))
      (∑ i ∈ s, inner ℂ (opCLM h (finVec s g) i) (finVec s g i)) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simp [finVec_apply, hi]
  rw [h1.unique h2, star_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [opCLM_finVec_apply, finVec_apply, if_pos hi, RCLike.inner_apply, star_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul', Complex.star_def, map_mul, starRingEnd_self_apply]
  ring

private lemma opCLM_isPositive {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) :
    (opCLM h).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  -- the set of real non-negative complex numbers is closed
  have hclosed : IsClosed {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  -- finite truncations converge to `x`
  have hx : Tendsto (fun s : Finset I => finVec s x) atTop (𝓝 x) := by
    simpa [HasSum, finVec] using lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x
  have hlim : Tendsto (fun s : Finset I => inner ℂ (opCLM h (finVec s x)) (finVec s x)) atTop
      (𝓝 (inner ℂ (opCLM h x) x)) :=
    (((opCLM h).continuous.tendsto x).comp hx).inner hx
  have hmem : inner ℂ (opCLM h x) x ∈ {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} := by
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun s => ?_)
    have h3 := h.psd s x
    rw [Set.mem_ofPred_eq, inner_opCLM_finVec]
    simp only [Complex.star_def, Complex.conj_im, Complex.conj_re, neg_eq_zero]
    exact ⟨h3.1, h3.2⟩
  exact ⟨Complex.ext rfl (by simpa using hmem.1.symm), hmem.2⟩

/-! ### Square root -/

/-- A positive operator on a complex Hilbert space has a self-adjoint square root. -/
private lemma exists_sqrt_op {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : A.IsPositive) :
    ∃ B : H →L[ℂ] H, (∀ x y, inner ℂ (B x) y = inner ℂ x (B y)) ∧ ∀ x, B (B x) = A x := by
  have h0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr hA
  have hsa : IsSelfAdjoint (CFC.sqrt A) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  have hmul : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A h0
  refine ⟨CFC.sqrt A, fun x y => ?_, fun x => ?_⟩
  · have h := ContinuousLinearMap.adjoint_inner_left (CFC.sqrt A) y x
    rw [hsa.adjoint_eq] at h
    exact h
  · conv_rhs => rw [← hmul]
    rfl

/-! ### Nuclear expansions from countable families -/

/-- A countable rank-one family with summable weights gives a nuclear expansion. -/
private lemma symmetric_expansion_family {I ι : Type} [Countable ι] {X : Matrix I I ℂ}
    (L : ι → Hilbert I) (hw : Summable fun a => ‖L a‖ * ‖L a‖)
    (hX : ∀ i j, HasSum (fun a => L a i * star (L a j)) (X i j)) : ∃ e : NuclearExpansion X, e.left = e.right := by
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  have key1 : (fun k => ‖Function.extend g L 0 k‖ * ‖Function.extend g L 0 k‖) =
      Function.extend g (fun a => ‖L a‖ * ‖L a‖) 0 := by
    funext k
    by_cases hk : ∃ a, g a = k
    · obtain ⟨a, rfl⟩ := hk
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]
  have key2 : ∀ i j, (fun k => (Function.extend g L 0 k) i * star ((Function.extend g L 0 k) j)) =
      Function.extend g (fun a => L a i * star (L a j)) 0 := by
    intro i j
    funext k
    by_cases hk : ∃ a, g a = k
    · obtain ⟨a, rfl⟩ := hk
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]
  exact ⟨{ left := Function.extend g L 0
           right := Function.extend g L 0
           summable := by
             rw [key1]
             exact (summable_extend_zero hg).mpr hw
           coefficients := by
             intro i j
             rw [key2 i j, tsum_extend_zero hg]
             exact (hX i j).tsum_eq.symm }, rfl⟩

/-- Trace class from positivity and a summable diagonal: `X i j = ∑ₘ (B eₘ) i * conj ((B eₘ) j)` with
`B = X^{1/2}`. -/
private lemma from_psd {I : Type} [Countable I] [DecidableEq I] {X : Matrix I I ℂ}
    (h : PsdTr X) : ∃ e : NuclearExpansion X, e.left = e.right := by
  obtain ⟨B, hBsa, hBB⟩ := exists_sqrt_op (opCLM h) (opCLM_isPositive h)
  have hentry : ∀ i j, inner ℂ (B (lp.single 2 i (1 : ℂ))) (B (lp.single 2 j (1 : ℂ))) = X i j := by
    intro i j
    rw [hBsa, hBB, opCLM_entry]
  have hcoord : ∀ m i, (B (lp.single 2 i (1 : ℂ))) m = star ((B (lp.single 2 m (1 : ℂ))) i) := by
    intro m i
    have h1 : inner ℂ (lp.single 2 m (1 : ℂ) : Hilbert I) (B (lp.single 2 i (1 : ℂ))) =
        (B (lp.single 2 i (1 : ℂ))) m := by
      rw [lp.inner_single_left]
      simp
    have h2 : inner ℂ (B (lp.single 2 m (1 : ℂ))) (lp.single 2 i (1 : ℂ) : Hilbert I) =
        star ((B (lp.single 2 m (1 : ℂ))) i) := by
      rw [lp.inner_single_right]
      simp
    rw [← h1, ← hBsa, h2]
  refine symmetric_expansion_family (ι := I) (fun m => B (lp.single 2 m (1 : ℂ))) ?_ ?_
  · refine h.summ.congr fun m => ?_
    have h1 := hentry m m
    rw [inner_self_eq_norm_sq_to_K] at h1
    rw [← h1]
    simp [sq]
  · intro i j
    have hs := lp.hasSum_inner (𝕜 := ℂ) (B (lp.single 2 i (1 : ℂ))) (B (lp.single 2 j (1 : ℂ)))
    rw [hentry] at hs
    refine hs.congr_fun fun m => ?_
    rw [RCLike.inner_apply, hcoord m i, hcoord m j, Complex.star_def,
      starRingEnd_self_apply, mul_comm]

/-- A density admits a positive nuclear expansion obtained from its positive square root. -/
theorem positive_expansion {I : Type} [Countable I] (X : Matrix I I ℂ) (h : IsDensity X) :
    ∃ e : NuclearExpansion X, e.left=e.right := by
  classical
  exact from_psd ⟨h.2.1,h.2.2.1,h.2.2.2⟩
end GaussianUncertainty
end
end

namespace PureInfidelity
noncomputable section
open Fock
open BosonicLearn AgnGaussTomo
open scoped ComplexConjugate

private lemma ensemble {I : Type} [Countable I] (ρ : State I) (v : Hilbert I) :
    ∃ l : ℕ → Hilbert I, HasSum (fun k => ‖l k‖^2) 1 ∧
      HasSum (fun k => ‖⟪v,l k⟫_ℂ‖^2)
        (∑' i, ∑' j, ρ.coefficients i j * rankOne v j i).re ∧
      ∀ i j, HasSum (fun k => l k i * star (l k j)) (ρ.coefficients i j) := by
  classical
  obtain ⟨e,he⟩ := GaussianUncertainty.positive_expansion ρ.coefficients ρ.density
  let l := e.left
  have hs : Summable (fun k => ‖l k‖ * ‖l k‖) := by simpa only [l, ← he] using e.summable
  let A := nucOp l l
  have hA : IsNuc A l l := nucOp_isNuc l l hs
  have hmat : matOf A = ρ.coefficients := by
    funext i j
    rw [e.coefficients, ← he, ← (isNuc_entry hA i j).tsum_eq]
  have hn : HasSum (fun k => ‖l k‖^2) 1 := by
    have ht := Complex.reCLM.hasSum (isNuc_trace hA)
    change HasSum (fun i => (matOf A i i).re) (∑' k, ⟪l k,l k⟫_ℂ).re at ht
    rw [hmat] at ht
    have hsq : (∑' k, ⟪l k,l k⟫_ℂ).re = ∑' k, ‖l k‖^2 := by
      have eh (k : ℕ) : ⟪l k,l k⟫_ℂ = ((‖l k‖^2:ℝ):ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      simp_rw [eh]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hsq] at ht
    rw [← ρ.density.2.2.2, ht.tsum_eq]
    exact (by simpa [sq] using hs.hasSum)
  refine ⟨l,hn,?_,fun i j => hmat ▸ isNuc_entry hA i j⟩
  have hover : (∑' i, ∑' j, ρ.coefficients i j * rankOne v j i) = ⟪v,A v⟫_ℂ := by
    rw [← hmat, lp.inner_eq_tsum]
    apply tsum_congr; intro i
    calc
      _ = ∑' j, (v j * (A (bv j)) i) * star (v i) := by
        apply tsum_congr; intro j; simp only [matOf,rankOne]; ring
      _ = (A v) i * star (v i) := ((clm_apply_hasSum A v i).mul_right (star (v i))).tsum_eq
      _ = _ := by rfl
  rw [hover]
  have h := Complex.reCLM.hasSum ((innerSL ℂ v).hasSum (hA.2 v))
  refine h.congr_fun fun k => ?_
  change ‖⟪v,l k⟫_ℂ‖^2 = (⟪v,⟪l k,v⟫_ℂ • l k⟫_ℂ).re
  rw [inner_smul_right, ← inner_conj_symm (l k) v, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private def residual {I : Type} (v x : Hilbert I) : Hilbert I := x - ⟪v,x⟫_ℂ • v
private def other {I : Type} (v x : Hilbert I) : Hilbert I :=
  ((‖x‖^2:ℝ) : ℂ) • v - ⟪x,v⟫_ℂ • x

private lemma residual_sq {I : Type} (v x : Hilbert I) (hv : ‖v‖=1) :
    ‖residual v x‖^2 = ‖x‖^2 - ‖⟪v,x⟫_ℂ‖^2 := by
  rw [residual, @norm_sub_sq ℂ, inner_smul_right, ← inner_conj_symm x v, Complex.mul_conj]
  simp [hv, norm_smul, -Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  ring

private lemma other_norm {I : Type} (v x : Hilbert I) (hv : ‖v‖=1) :
    ‖other v x‖ = ‖x‖ * ‖residual v x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have hnv : ‖((‖x‖^2:ℝ):ℂ) • v‖ = ‖x‖^2 := by
    rw [norm_smul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [other, @norm_sub_sq ℂ, hnv, inner_smul_left, inner_smul_right, mul_pow, residual_sq v x hv]
  rw [show ⟪x,v⟫_ℂ = conj ⟪v,x⟫_ℂ from (inner_conj_symm x v).symm, Complex.conj_mul']
  simp [norm_smul, -Complex.ofReal_pow]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, norm_inner_symm x v]
  ring

private lemma two_terms {I : Type} (v x : Hilbert I) (i j : I) :
    x i * star (residual v x j) + (-other v x i) * star (v j) =
      x i * star (x j) - ((‖x‖^2:ℝ):ℂ) * rankOne v i j := by
  change x i * star (x j - ⟪v,x⟫_ℂ * v j) +
      (-(((‖x‖^2:ℝ):ℂ)*v i - ⟪x,v⟫_ℂ * x i)) * star (v j) = _
  rw [star_sub, star_mul', show star ⟪v,x⟫_ℂ = ⟪x,v⟫_ℂ from inner_conj_symm x v]
  unfold rankOne; ring

private lemma cost {I : Type} (l : ℕ → Hilbert I) (v : Hilbert I) (hv : ‖v‖=1)
    (hn : HasSum (fun k => ‖l k‖^2) 1) {F : ℝ}
    (hf : HasSum (fun k => ‖⟪v,l k⟫_ℂ‖^2) F) :
    Summable (fun k => ‖l k‖ * ‖residual v (l k)‖) ∧
      (∑' k, ‖l k‖ * ‖residual v (l k)‖) ≤ Real.sqrt (1-F) := by
  have hr : HasSum (fun k => ‖residual v (l k)‖^2) (1-F) :=
    (hn.sub hf).congr_fun fun k => residual_sq v (l k) hv
  have bd (s : Finset ℕ) : ∑ k ∈ s, ‖l k‖ * ‖residual v (l k)‖ ≤ Real.sqrt (1-F) := by
    have ha := hn.summable.sum_le_tsum s fun i _ => sq_nonneg ‖l i‖
    have hb := hr.summable.sum_le_tsum s fun i _ => sq_nonneg ‖residual v (l i)‖
    rw [hn.tsum_eq] at ha
    rw [hr.tsum_eq] at hb
    exact (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans (by
      simpa using mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs := summable_of_sum_le (fun k => mul_nonneg (norm_nonneg (l k)) (norm_nonneg (residual v (l k)))) bd
  exact ⟨hs,hs.tsum_le_of_sum_le bd⟩

private lemma coordinate_series {I : Type} (L R : ℕ → Hilbert I)
    (h : Summable (fun k => ‖L k‖*‖R k‖)) (i j : I) :
    Summable (fun k => L k i * star (R k j)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro k
  simp only [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
    (norm_nonneg _) (norm_nonneg _)

/-- The upper Fuchs–van de Graaf inequality when the comparison state is pure,
for any countable basis and the nuclear trace norm on coefficient arrays. -/
theorem trace_dist_pure {I : Type} [Countable I] (ρ : State I) (v : Hilbert I) (hv : ‖v‖=1) :
    traceDist ρ.coefficients (rankOne v) ≤ ENNReal.ofReal (Real.sqrt
      (1 - (∑' i, ∑' j, ρ.coefficients i j * rankOne v j i).re)) := by
  classical
  obtain ⟨l,hn,hf,hmat⟩ := ensemble ρ v
  obtain ⟨hs,hcost⟩ := cost l v hv hn hf
  let r (k : ℕ) := residual v (l k)
  let t (k : ℕ) := -other v (l k)
  let w (k : ℕ) := ‖l k‖*‖r k‖
  have ht (k) : ‖t k‖*‖v‖ = w k := by simp [t,w,r,other_norm v _ hv,hv]
  let e := Equiv.natSumNatEquivNat
  let L : ℕ ⊕ ℕ → Hilbert I := Sum.elim l t
  let R : ℕ ⊕ ℕ → Hilbert I := Sum.elim r (fun _ => v)
  have hw : HasSum (fun k : ℕ => ‖L (e.symm k)‖ * ‖R (e.symm k)‖) ((∑' k, w k) + ∑' k, w k) := by
    apply e.hasSum_iff.mp
    simp only [Function.comp_def,Equiv.symm_apply_apply]
    apply HasSum.sum
    · exact hs.hasSum
    · exact hs.hasSum.congr_fun ht
  have coeff (i j : I) : HasSum (fun k : ℕ => L (e.symm k) i * star (R (e.symm k) j))
      ((ρ.coefficients-rankOne v) i j) := by
    let f k := l k i * star (r k j)
    let g k := t k i * star (v j)
    have h₁ : Summable f := coordinate_series l r hs i j
    have h₂ : Summable g := coordinate_series t (fun _ => v) (hs.congr fun k => (ht k).symm) i j
    have hw' := (Complex.hasSum_ofReal.mpr hn).mul_right (rankOne v i j)
    have hg : HasSum (fun k => f k + g k) ((ρ.coefficients-rankOne v) i j) := by
      have hd := (hmat i j).sub hw'
      simp only [Complex.ofReal_one,one_mul] at hd
      exact hd.congr_fun fun k => two_terms v (l k) i j
    rw [hg.unique (h₁.hasSum.add h₂.hasSum)]
    apply e.hasSum_iff.mp
    simp only [Function.comp_def,Equiv.symm_apply_apply]
    exact HasSum.sum h₁.hasSum h₂.hasSum
  let E : NuclearExpansion (ρ.coefficients-rankOne v) :=
    ⟨L ∘ e.symm, R ∘ e.symm, hw.summable, fun i j => (coeff i j).tsum_eq.symm⟩
  have hweight := iInf_le (fun E : NuclearExpansion (ρ.coefficients-rankOne v) =>
    ENNReal.ofReal (∑' k, ‖E.left k‖*‖E.right k‖)) E
  change traceSize (ρ.coefficients-rankOne v) ≤ ENNReal.ofReal (∑' k, ‖L (e.symm k)‖*‖R (e.symm k)‖) at hweight
  rw [hw.tsum_eq] at hweight
  unfold traceDist
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  refine hweight.trans ?_
  rw [mul_two, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (add_le_add hcost hcost)

end
end PureInfidelity

open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.RealRegisters (Hilbert)
open BosonicLearn
open scoped ENNReal

theorem solution {I : Type} [Countable I] (ρ : State I)
    (v : Hilbert I) (hv : ‖v‖=1) :
    traceDist ρ.coefficients (rankOne v) ≤ ENNReal.ofReal (Real.sqrt
      (1 - (∑' i, ∑' j, ρ.coefficients i j * rankOne v j i).re)) :=
  PureInfidelity.trace_dist_pure ρ v hv
