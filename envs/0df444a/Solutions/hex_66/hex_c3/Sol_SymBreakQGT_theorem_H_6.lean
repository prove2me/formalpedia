-- Prove2me | solution 1 for SymBreakQGT.theorem_H_6
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:49:12.921757+00:00
-- url     : https://prove2.me/submissions/ec47d4ac-035f-445d-86fc-82e36936a95e

import Mathlib.Topology.Sequences
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

/-- Split a linear map onto its image, then extend the section to the ambient space. -/
private theorem innerInverse {h : Type*} [Fintype h] [DecidableEq h]
    (A : Matrix h h ℂ) : ∃ G : Matrix h h ℂ, A * G * A = A := by
  let f := Matrix.toLin' A
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L, hL⟩ := g.exists_extend
  refine ⟨Matrix.toLin'.symm L, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  have he : L (f x) = g (f.rangeRestrict x) := DFunLike.congr_fun hL (f.rangeRestrict x)
  change f (L (f x)) = f x
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))

/-- Construct the orthogonal projection onto the column space of D in the form D W. -/
private theorem projectionFactor {h k : Type*} [Fintype h] [DecidableEq h]
    [Fintype k] [DecidableEq k] (D : Matrix k h ℂ) :
    ∃ W : Matrix h k ℂ, D * W * D = D ∧ (1 - (D * W)ᴴ * (D * W)).PosSemidef := by
  obtain ⟨G, hG⟩ := innerInverse (Dᴴ * D)
  let W := G * Dᴴ
  have hs : D * W * D = D := by
    have h0 : D * (W * D - 1) = 0 := by
      apply (conjTranspose_mul_self_mul_eq_zero D _).mp
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
      simpa only [W, Matrix.mul_assoc] using hG
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at h0
  let P := D * W
  have hpp : P * Pᴴ = Pᴴ := by
    have he : P * D = D := hs
    change P * (D * (G * Dᴴ))ᴴ = (D * (G * Dᴴ))ᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
  have hp : Pᴴ = P := by
    have he := congrArg Matrix.conjTranspose hpp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hpp] at he
    exact he
  refine ⟨W, hs, ?_⟩
  change (1 - Pᴴ * P).PosSemidef
  have hi : P * P = P := by rwa [hp] at hpp
  have hp' := posSemidef_conjTranspose_mul_self (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at hp'
  rwa [hp, hi]

/-- Gram domination is preserved by right multiplication with the same matrix. -/
private theorem restrictGram {h k₁ k₂ l : Type*} [Fintype h] [Fintype k₁]
    [Fintype k₂] [Fintype l] {A : Matrix k₁ h ℂ} {B : Matrix k₂ h ℂ}
    (hAB : (Aᴴ * A - Bᴴ * B).PosSemidef) (T : Matrix h l ℂ) :
    ((A * T)ᴴ * (A * T) - (B * T)ᴴ * (B * T)).PosSemidef := by
  simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
    hAB.conjTranspose_mul_mul_same T

private theorem contraction {h k₁ k₂ : Type*} [Fintype h] [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    (D₁ : Matrix k₁ h ℂ) (D₂ : Matrix k₂ h ℂ)
    (hD : (D₁ᴴ * D₁ - D₂ᴴ * D₂).PosSemidef) :
    ∃ K : Matrix k₂ k₁ ℂ, (1 - Kᴴ * K).PosSemidef ∧ D₂ = K * D₁ := by
  classical
  obtain ⟨W, hs, hp⟩ := projectionFactor D₁
  -- The Gram bound forces D₂ to vanish on the kernel of D₁.
  let T := 1 - W * D₁
  have ht : D₁ * T = 0 := by
    rw [show T = 1 - W * D₁ from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hs, sub_self]
  have hz : D₂ * T = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    apply le_antisymm _ (posSemidef_conjTranspose_mul_self _).nonneg
    have hb := restrictGram hD T
    rw [ht, Matrix.mul_zero] at hb
    exact hb
  refine ⟨D₂ * W, ?_, ?_⟩
  · exact le_trans (show (D₂ * W)ᴴ * (D₂ * W) ≤ (D₁ * W)ᴴ * (D₁ * W) from
      restrictGram hD W) hp
  · change D₂ * (1 - W * D₁) = 0 at hz
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hz

private theorem schur {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℂ) (N : Matrix n n ℂ) (hM : M.PosDef) (hN : N.PosDef) (Y : Matrix m n ℂ) :
    (M - Y * N * Yᴴ).PosSemidef ↔ (N⁻¹ - Yᴴ * M⁻¹ * Y).PosSemidef := by
  let _ := hM.isUnit.invertible
  let _ := hN.isUnit.invertible
  let _ := hN.inv.isUnit.invertible
  -- Take the two Schur complements of the same Hermitian block matrix.
  have h := PosDef.fromBlocks₂₂ M Y hN.inv
  rw [inv_inv_of_invertible] at h
  exact h.symm.trans (PosDef.fromBlocks₁₁ Y N⁻¹ hM)

private theorem singleMetric {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (H₁ : Matrix m₁ m₁ ℂ) (H₂ : Matrix m₂ m₂ ℂ) (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef)
    (C₁ : Matrix m₁ p ℂ) (C₂ : Matrix m₂ p ℂ) :
    (∃ Y : Matrix m₂ m₁ ℂ, Y * C₁ = C₂ ∧ (H₂ - Y * H₁ * Yᴴ).PosSemidef) ↔
      (C₁ᴴ * H₁⁻¹ * C₁ - C₂ᴴ * H₂⁻¹ * C₂).PosSemidef := by
  constructor
  · rintro ⟨Y, rfl, hY⟩
    have h := (schur H₂ H₁ hH₂ hH₁ Y).mp hY
    simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
      h.conjTranspose_mul_mul_same C₁
  · intro hC
    -- Normalize the two weighted Gram matrices, then factor by a contraction.
    obtain ⟨B₁, hb₁⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH₁.inv.posSemidef.nonneg
    obtain ⟨B₂, hb₂⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH₂.inv.posSemidef.nonneg
    rw [Matrix.star_eq_conjTranspose] at hb₁ hb₂
    have hu₂ : IsUnit B₂ := isUnit_of_mul_isUnit_right
      (show IsUnit (B₂ᴴ * B₂) from hb₂ ▸ hH₂.inv.isUnit)
    let _ := hu₂.invertible
    obtain ⟨K, hK, he⟩ := contraction (B₁ * C₁) (B₂ * C₂) (by
      simpa only [hb₁, hb₂, conjTranspose_mul, Matrix.mul_assoc] using hC)
    let Y := B₂⁻¹ * (K * B₁)
    have hY : B₂ * Y = K * B₁ := Matrix.mul_inv_cancel_left_of_invertible _ _
    refine ⟨Y, ?_, (schur H₂ H₁ hH₂ hH₁ Y).mpr ?_⟩
    · change B₂⁻¹ * (K * B₁) * C₁ = C₂
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← he, Matrix.inv_mul_cancel_left_of_invertible]
    · have hgram : Yᴴ * H₂⁻¹ * Y = (K * B₁)ᴴ * (K * B₁) := by
        rw [hb₂, ← hY, conjTranspose_mul B₂ Y]
        simp only [Matrix.mul_assoc]
      rw [hgram, hb₁]
      simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc] using hK.conjTranspose_mul_mul_same B₁

namespace QGTInterpolated
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Upper bounds achievable with one common interpolating matrix. -/
def attainable (P Q : Matrix m m ℂ) (C : Matrix m p ℂ) (D : Matrix n p ℂ) :
    Set (Matrix n n ℂ × Matrix n n ℂ) :=
  {z | ∃ Y : Matrix n m ℂ, Y * C = D ∧ Y * P * Yᴴ ≤ z.1 ∧ Y * Q * Yᴴ ≤ z.2}

omit [DecidableEq n] in
theorem blockIff {P : Matrix m m ℂ} (hP : P.PosDef)
    (A : Matrix n n ℂ) (Y : Matrix n m ℂ) :
    (fromBlocks A Y Yᴴ P⁻¹).PosSemidef ↔ Y * P * Yᴴ ≤ A := by
  let _ := hP.isUnit.invertible
  let _ := hP.inv.isUnit.invertible
  rw [PosDef.fromBlocks₂₂ A Y hP.inv, inv_inv_of_invertible]
  rfl

omit [DecidableEq n] in
theorem mixBound {P : Matrix m m ℂ} (hP : P.PosDef)
    {A B : Matrix n n ℂ} {Y Z : Matrix n m ℂ}
    (hY : Y * P * Yᴴ ≤ A) (hZ : Z * P * Zᴴ ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • Y + b • Z) * P * (a • Y + b • Z)ᴴ ≤ a • A + b • B := by
  have h := (((blockIff hP A Y).mpr hY).smul ha).add (((blockIff hP B Z).mpr hZ).smul hb)
  rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, ← add_smul, hab, one_smul] at h
  apply (blockIff hP _ _).mp
  simpa only [conjTranspose_add, conjTranspose_smul, star_trivial] using h

omit [DecidableEq n] in
theorem convexAttainable {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ) :
    Convex ℝ (attainable P Q C D) := by
  rintro A ⟨Y, hy, hp, hq⟩ B ⟨Z, hz, hp', hq'⟩ a b ha hb hab
  refine ⟨a • Y + b • Z, ?_, mixBound hP hp hp' ha hb hab, mixBound hQ hq hq' ha hb hab⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hy, hz, ← add_smul, hab, one_smul]

open scoped Matrix.Norms.L2Operator in
theorem psdClosed : IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  simp_rw [← Matrix.nonneg_iff_posSemidef]
  exact CStarAlgebra.isClosed_nonneg

open scoped Matrix.Norms.Elementwise

omit [DecidableEq m] [DecidableEq n] in
theorem normBound {A : Matrix n n ℂ} {Z : Matrix n m ℂ} (h : Z * Zᴴ ≤ A) :
    ‖Z‖ ≤ Real.sqrt ‖A‖ := by
  apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i j
  apply Real.le_sqrt_of_sq_le
  have hd := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i := i))).1
  rw [Matrix.sub_apply, Complex.sub_re, sub_nonneg, Matrix.mul_apply, Complex.re_sum] at hd
  simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at hd
  exact (Finset.single_le_sum (f := fun k => ‖Z i k‖ ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (hd.trans
      ((Complex.re_le_norm _).trans (Matrix.norm_entry_le_entrywise_sup_norm A)))

omit [DecidableEq n] in
theorem extractBounded {P : Matrix m m ℂ} (hP : P.PosDef)
    (A : ℕ → Matrix n n ℂ) {X : Matrix n n ℂ} (ha : Tendsto A atTop (𝓝 X))
    (Y : ℕ → Matrix n m ℂ) (hy : ∀ j, Y j * P * (Y j)ᴴ ≤ A j) :
    ∃ L : Matrix n m ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 L) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have hu : IsUnit Bᴴ := isUnit_of_mul_isUnit_left (show IsUnit (Bᴴ * B) from hB ▸ hP.isUnit)
  let _ := hu.invertible
  obtain ⟨c, hc⟩ := ha.norm.bddAbove_range
  let Z := fun i => Y i * Bᴴ
  have hz (i : ℕ) : Z i ∈ Metric.closedBall (0 : Matrix n m ℂ) (Real.sqrt c) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (normBound (A := A i) ?_).trans (Real.sqrt_le_sqrt (hc (Set.mem_range_self i)))
    simpa only [Z, hB, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hy i
  obtain ⟨T, _, φ, hφ, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hz
  refine ⟨T * (Bᴴ)⁻¹, φ, hφ, ?_⟩
  have hcont : Continuous fun W : Matrix n m ℂ => W * (Bᴴ)⁻¹ :=
    continuous_id.matrix_mul continuous_const
  have hv := (hcont.tendsto T).comp ht
  simpa only [Function.comp_def, Z, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
    Matrix.mul_one] using hv

omit [DecidableEq n] in
theorem closedAttainable {P : Matrix m m ℂ} (hP : P.PosDef) (Q : Matrix m m ℂ)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ) :
    IsClosed (attainable P Q C D) := by
  let _ : FirstCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (FirstCountableTopology (n → n → ℂ))
  classical
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  change ∀ i, ∃ Y : Matrix n m ℂ, Y * C = D ∧ Y * P * Yᴴ ≤ (u i).1 ∧ Y * Q * Yᴴ ≤ (u i).2 at hu
  choose Y hy hp hq using hu
  obtain ⟨L, φ, hφ, hl⟩ := extractBounded hP _ hx.fst_nhds Y hp
  have he : IsClosed {W : Matrix n m ℂ | W * C = D} :=
    isClosed_eq (continuous_id.matrix_mul continuous_const) continuous_const
  have bound (H : Matrix m m ℂ) (a : ℕ → Matrix n n ℂ) {A : Matrix n n ℂ}
      (ha : Tendsto a atTop (𝓝 A)) (hb : ∀ j, Y j * H * (Y j)ᴴ ≤ a j) :
      L * H * Lᴴ ≤ A := by
    have hf : Continuous fun W : Matrix n m ℂ => W * H * Wᴴ :=
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose
    exact psdClosed.mem_of_tendsto ((ha.comp hφ.tendsto_atTop).sub ((hf.tendsto L).comp hl))
      (Eventually.of_forall fun j => hb (φ j))
  exact ⟨L, he.mem_of_tendsto hl (Eventually.of_forall fun j => hy (φ j)),
    bound P _ hx.fst_nhds hp, bound Q _ hx.snd_nhds hq⟩

/-- A positive functional, restricted to Hermitian matrices, is a trace pairing.
We use twice the real part to avoid a normalization in the symmetrization. -/
theorem traceRepresentation (f : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (hf : ∀ A : Matrix n n ℂ, A.PosSemidef → 0 ≤ (f A).re) :
    ∃ R : Matrix n n ℂ, R.PosSemidef ∧
      ∀ A : Matrix n n ℂ, A.IsHermitian → (R * A).trace.re = 2 * (f A).re := by
  let M : Matrix n n ℂ := Matrix.of fun i j => f (Matrix.single j i 1)
  have hm (A : Matrix n n ℂ) : (M * A).trace = f A := by
    induction A using Matrix.induction_on' with
    | h_zero => rw [Matrix.mul_zero, trace_zero, map_zero]
    | h_add _ _ hp hq => rw [Matrix.mul_add, trace_add, hp, hq, map_add]
    | h_std_basis i j z =>
      rw [trace_mul_single]
      have hz : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hz, map_smul, smul_eq_mul, mul_comm z]
      rfl
  let R := M + Mᴴ
  have he (A : Matrix n n ℂ) (hA : A.IsHermitian) :
      (R * A).trace = ((2 * (f A).re : ℝ) : ℂ) := by
    have he' : (Mᴴ * A).trace = star (M * A).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, trace_mul_comm]
    rw [show R = M + Mᴴ from rfl, Matrix.add_mul, trace_add, he', hm]
    exact Complex.add_conj _
  refine ⟨R, ?_, fun A ha => by rw [he A ha, Complex.ofReal_re]⟩
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · change (M + Mᴴ)ᴴ = M + Mᴴ
    rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  intro x
  have hx := posSemidef_vecMulVec_self_star x
  rw [dotProduct_comm, ← trace_vecMulVec, ← mul_vecMulVec, he _ hx.isHermitian,
    Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (by norm_num) (hf _ hx), rfl⟩

/-- Growth along a positive ray forces nonnegative slope. -/
theorem slope {u v t : ℝ} (h : ∀ a : ℝ, 0 ≤ a → t < u + a * v) : 0 ≤ v := by
  by_contra! hv
  have hu := h 0 le_rfl
  rw [zero_mul, add_zero] at hu
  have hn := h ((t-u)/v) (div_nonneg_of_nonpos (sub_nonpos.mpr hu.le) hv.le)
  rw [div_mul_cancel₀ _ (ne_of_lt hv)] at hn
  linarith

/-- Diagonalize two positive forms by one change of variables after normalizing
their sum. The complementary weights lie in the closed unit interval. -/
theorem simultaneous {R S : Matrix n n ℂ} (hr : R.PosSemidef) (hs : S.PosSemidef)
    (h : (R + S).PosDef) :
    ∃ (T : Matrix n n ℂ) (t : n → ℝ), IsUnit T ∧ (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      R = Tᴴ * diagonal (fun i => (t i : ℂ)) * T ∧
      S = Tᴴ * diagonal (fun i => ((1 - t i : ℝ) : ℂ)) * T := by
  obtain ⟨L, hl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hl
  have hu : IsUnit L := isUnit_of_mul_isUnit_right (show IsUnit (Lᴴ * L) from hl ▸ h.isUnit)
  let _ := hu.invertible
  let M := L⁻¹ᴴ * R * L⁻¹
  have hm : M.PosSemidef := hr.conjTranspose_mul_mul_same _
  let U := hm.isHermitian.eigenvectorUnitary
  let t := hm.isHermitian.eigenvalues
  let E := diagonal fun i => (t i : ℂ)
  have hd : M = (U : Matrix n n ℂ) * E * (U : Matrix n n ℂ)ᴴ := by
    have hsp := hm.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    exact hsp
  let T := (U : Matrix n n ℂ)ᴴ * L
  have ht : IsUnit T := (Unitary.isUnit_coe (U := U)).star.mul hu
  have h1 : Tᴴ * T = R + S := by
    have hU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
    rw [hl, show T = (U : Matrix n n ℂ)ᴴ * L from rfl, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ L, hU, Matrix.one_mul]
  have hR : R = Tᴴ * E * T := by
    have hcon : Lᴴ * M * L = R := by
      have he : Lᴴ * L⁻¹ᴴ = 1 := by
        rw [← conjTranspose_mul, Matrix.inv_mul_of_invertible, conjTranspose_one]
      unfold M
      rw [← Matrix.mul_assoc Lᴴ _ L⁻¹, Matrix.inv_mul_cancel_right_of_invertible,
        ← Matrix.mul_assoc, he, Matrix.one_mul]
    rw [hd] at hcon
    simpa only [T, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hcon.symm
  have hS : S = Tᴴ * (1 - E) * T := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h1, ← hR, add_sub_cancel_left]
  have hp : (1 - E).PosSemidef := by
    apply ht.posSemidef_star_left_conjugate_iff.mp
    rw [Matrix.star_eq_conjTranspose, ← hS]
    exact hs
  refine ⟨T, t, ht, fun i => ⟨hm.eigenvalues_nonneg i, ?_⟩, hR, ?_⟩
  · have hi := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1
    rwa [Matrix.sub_apply, Complex.sub_re, Matrix.one_apply_eq, Complex.one_re,
      show E = diagonal (fun j => (t j : ℂ)) from rfl, diagonal_apply_eq, Complex.ofReal_re,
      sub_nonneg] at hi
  · have he : 1 - E = diagonal (fun i => ((1 - t i : ℝ) : ℂ)) := by
      rw [← diagonal_one, show E = diagonal (fun j => (t j : ℂ)) from rfl, diagonal_sub]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← he]
    exact hS


/-- The value of a trace pairing splits over rows in diagonal coordinates. -/
theorem rowTrace (T A : Matrix n n ℂ) (t : n → ℝ) :
    ((Tᴴ * diagonal (fun i => (t i : ℂ)) * T) * A).trace.re =
      ∑ i, t i * ((T * A * Tᴴ) i i).re := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm Tᴴ, Matrix.mul_assoc,
    Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

omit [DecidableEq m] [DecidableEq n] in
theorem sameRow (T : Matrix n n ℂ) (P : Matrix m m ℂ) (Y Z : Matrix n m ℂ) (i : n)
    (h : ∀ j, (T * Y) i j = (T * Z) i j) :
    (T * (Y * P * Yᴴ) * Tᴴ) i i = (T * (Z * P * Zᴴ) * Tᴴ) i i := by
  have eq (W : Matrix n m ℂ) :
      T * (W * P * Wᴴ) * Tᴴ = (T * W) * P * (T * W)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [eq Y, eq Z]
  simp only [Matrix.mul_apply, conjTranspose_apply, h]

omit [DecidableEq m] [DecidableEq n] in
theorem weightedRow (T : Matrix n n ℂ) (P Q : Matrix m m ℂ) (A B : Matrix n n ℂ)
    (Y : Matrix n m ℂ) (t : ℝ) (i : n)
    (h : Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ ≤
      (t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B) :
    t * ((T * (Y * P * Yᴴ) * Tᴴ) i i).re + (1 - t) * ((T * (Y * Q * Yᴴ) * Tᴴ) i i).re ≤
    t * ((T * A * Tᴴ) i i).re + (1 - t) * ((T * B * Tᴴ) i i).re := by
  have h0 := (Complex.nonneg_iff.mp
    (((Matrix.le_iff.mp h).mul_mul_conjTranspose_same T).diag_nonneg (i := i))).1
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] using h0

omit [DecidableEq m] in
theorem weightedWitness (P Q : Matrix m m ℂ) (A B : Matrix n n ℂ)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ Y : Matrix n m ℂ, Y * C = D ∧
      Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ ≤
      (t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B)
    {R S : Matrix n n ℂ} (hr : R.PosSemidef) (hs : S.PosSemidef)
    (hrs : (R + S).PosDef) :
    ∃ Y : Matrix n m ℂ, Y * C = D ∧
      (R * (Y * P * Yᴴ)).trace.re + (S * (Y * Q * Yᴴ)).trace.re ≤
      (R * A).trace.re + (S * B).trace.re := by
  obtain ⟨T, t, ht, hmem, hR, hS⟩ := simultaneous hr hs hrs
  let _ := ht.invertible
  choose Z hz he using fun i => h (t i) (hmem i)
  -- Row i needs only the witness for t i. Put those rows in the same matrix.
  let W := Matrix.of fun i j => (T * Z i) i j
  let Y := T⁻¹ * W
  have hty : T * Y = W := Matrix.mul_inv_cancel_left_of_invertible _ _
  have row (i : n) (j : m) : (T * Y) i j = (T * Z i) i j := by rw [hty]; rfl
  have hw : W * C = T * D := by
    ext i j
    change (T * Z i * C) i j = _
    rw [Matrix.mul_assoc, hz]
  refine ⟨Y, ?_, ?_⟩
  · change T⁻¹ * W * C = D
    rw [Matrix.mul_assoc, hw, Matrix.inv_mul_cancel_left_of_invertible]
  rw [hR, hS, rowTrace, rowTrace, rowTrace, rowTrace, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sameRow T P Y (Z i) i (row i), sameRow T Q Y (Z i) i (row i)]
  exact weightedRow T P Q A B (Z i) (t i) i (he i)


/-- Separate an infeasible pair by two positive trace weights. -/
theorem separate {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ)
    {Z : Matrix n m ℂ} (hz : Z * C = D)
    (hn : (A, B) ∉ attainable P Q C D) :
    ∃ (R S : Matrix n n ℂ) (u : ℝ), R.PosSemidef ∧ S.PosSemidef ∧
      (R * A).trace.re + (S * B).trace.re < u ∧
      ∀ Y : Matrix n m ℂ, Y * C = D →
        u < (R * (Y * P * Yᴴ)).trace.re + (S * (Y * Q * Yᴴ)).trace.re := by
  let _ : LocallyConvexSpace ℝ (Matrix n n ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (n → n → ℂ))
  obtain ⟨f, u, hu, hf⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
    (convexAttainable hP hQ C D) (closedAttainable hP Q C D) hn
  change (f (A, B)).re < u at hu
  change ∀ z ∈ attainable P Q C D, u < (f z).re at hf
  let W := (Z * P * Zᴴ, Z * Q * Zᴴ)
  have hpos (L M : Matrix n n ℂ) (hl : L.PosSemidef) (hm : M.PosSemidef) :
      0 ≤ (f (L, M)).re := by
    apply slope (u := (f W).re) (t := u)
    intro a ha
    have hp : 0 ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha, rfl⟩
    have hx : W + (a : ℂ) • (L, M) ∈ attainable P Q C D :=
      ⟨Z, hz, le_add_of_nonneg_right (hl.smul hp).nonneg,
        le_add_of_nonneg_right (hm.smul hp).nonneg⟩
    have hv := hf _ hx
    simpa only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hv
  let g := f.toLinearMap.comp (LinearMap.inl ℂ (Matrix n n ℂ) (Matrix n n ℂ))
  let k := f.toLinearMap.comp (LinearMap.inr ℂ (Matrix n n ℂ) (Matrix n n ℂ))
  obtain ⟨R, hr, hg⟩ := traceRepresentation g (fun L hl => hpos L 0 hl .zero)
  obtain ⟨S, hs, hk⟩ := traceRepresentation k (fun M hm => hpos 0 M .zero hm)
  have split (L M : Matrix n n ℂ) (hl : L.IsHermitian) (hm : M.IsHermitian) :
      (R * L).trace.re + (S * M).trace.re = 2 * (f (L, M)).re := by
    rw [hg L hl, hk M hm, ← mul_add, ← Complex.add_re]
    change 2 * (f (L, 0) + f (0, M)).re = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨R, S, 2*u, hr, hs, ?_, fun Y hy => ?_⟩
  · rw [split A B hA.isHermitian hB.isHermitian]
    exact mul_lt_mul_of_pos_left hu (by norm_num)
  · rw [split _ _ (hP.posSemidef.mul_mul_conjTranspose_same Y).isHermitian
      (hQ.posSemidef.mul_mul_conjTranspose_same Y).isHermitian]
    exact mul_lt_mul_of_pos_left (hf _ ⟨Y, hy, le_rfl, le_rfl⟩) (by norm_num)


theorem perturb {R S A B : Matrix n n ℂ} {u : ℝ}
    (h : (R * A).trace.re + (S * B).trace.re < u) :
    ∃ ε : ℝ, 0 < ε ∧
      ((R + ε • (1 : Matrix n n ℂ)) * A).trace.re + (S * B).trace.re < u := by
  have hc : Continuous fun ε : ℝ =>
      (R * A).trace.re + ε * A.trace.re + (S * B).trace.re :=
    (continuous_const.add (continuous_id.mul continuous_const)).add continuous_const
  have hs : (R * A).trace.re + 0 * A.trace.re + (S * B).trace.re < u := by simpa using h
  have hε := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).eventually (gt_mem_nhds hs)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, he, ht⟩ := (hpos.and hε).exists
  refine ⟨ε, he, ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact ht

/-- Passing from individual weights to one common interpolant. -/
theorem commonWitness {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ Y : Matrix n m ℂ, Y * C = D ∧
      Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ ≤
      (t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B) :
    (A, B) ∈ attainable P Q C D := by
  by_contra hn
  obtain ⟨Z, hz, _⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨R, S, u, hr, hs, hlt, hsep⟩ := separate hP hQ hA hB C D hz hn
  -- Add a small positive multiple of the identity to the first dual weight.
  obtain ⟨ε, he, hε⟩ := perturb hlt
  have hr' : (R + ε • (1 : Matrix n n ℂ)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul he).add_posSemidef hr
  obtain ⟨Y, hy, hw⟩ := weightedWitness P Q A B C D h hr'.posSemidef hs
    (hr'.add_posSemidef hs)
  have hn0 := (Complex.nonneg_iff.mp
    (hP.posSemidef.mul_mul_conjTranspose_same Y).trace_nonneg).1
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hw
  linarith only [hsep Y hy, hw, hε, mul_nonneg he.le hn0]

omit [Fintype m] [DecidableEq m] in
theorem mixPositive {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q).PosDef := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    simpa using hQ
  · have hp : (0 : ℂ) < (t : ℂ) := by exact_mod_cast h
    have hq : (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ht.2, rfl⟩
    exact (hP.smul hp).add_posSemidef (hQ.posSemidef.smul hq)

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem boundMix {P Q : Matrix m m ℂ} {A B : Matrix n n ℂ} {Y : Matrix n m ℂ}
    (hp : (A - Y * P * Yᴴ).PosSemidef) (hq : (B - Y * Q * Yᴴ).PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B -
      Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ).PosSemidef := by
  have h1 : 0 ≤ (t : ℂ) := Complex.nonneg_iff.mpr ⟨ht.1, rfl⟩
  have h2 : 0 ≤ ((1 - t : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ht.2, rfl⟩
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact (hp.smul h1).add (hq.smul h2)

end QGTInterpolated

open QGTInterpolated

theorem solution {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (P₁ Q₁ : Matrix m₁ m₁ ℂ) (P₂ Q₂ : Matrix m₂ m₂ ℂ)
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef)
    (C₁ : Matrix m₁ p ℂ) (C₂ : Matrix m₂ p ℂ) :
    (∃ Y : Matrix m₂ m₁ ℂ, Y * C₁ = C₂ ∧ (P₂ - Y * P₁ * Yᴴ).PosSemidef ∧
        (Q₂ - Y * Q₁ * Yᴴ).PosSemidef) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (C₁ᴴ * ((t : ℂ) • P₁ + ((1 - t : ℝ) : ℂ) • Q₁)⁻¹ * C₁ -
          C₂ᴴ * ((t : ℂ) • P₂ + ((1 - t : ℝ) : ℂ) • Q₂)⁻¹ * C₂).PosSemidef := by
  constructor
  · rintro ⟨Y, hy, hp, hq⟩ t ht
    exact (singleMetric _ _ (mixPositive hP₁ hQ₁ ht) (mixPositive hP₂ hQ₂ ht) C₁ C₂).mp
      ⟨Y, hy, boundMix hp hq ht⟩
  · intro h
    apply commonWitness hP₁ hQ₁ hP₂ hQ₂ C₁ C₂
    intro t ht
    exact (singleMetric _ _ (mixPositive hP₁ hQ₁ ht) (mixPositive hP₂ hQ₂ ht) C₁ C₂).mpr (h t ht)
