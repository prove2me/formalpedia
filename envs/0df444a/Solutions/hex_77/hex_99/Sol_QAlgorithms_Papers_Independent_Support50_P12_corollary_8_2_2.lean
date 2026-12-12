-- Prove2me | solution 2 for QAlgorithms.Papers.Independent.Support50.P12.corollary_8_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:24:38.72665+00:00
-- url     : https://prove2.me/submissions/d48f35fb-dcd7-4dea-9440-7213628953ee

import Theorems.hex_39.hex_8b.Thm_TroppMatrixConcentration_ch8_jensen_isometric_compression
import Definitions.hex_f9.hex_f1.Def_QAlgorithms_Papers_Independent_Support50_P12

open Filter Matrix Set MeasureTheory Polynomial TroppMatrixConcentration
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology unitInterval NNReal ENNReal
open QAlgorithms.Papers.Independent.Support50.P12

noncomputable section

/-! ## Matrix monotonicity of the zero-based divided difference -/

private theorem spectrum_Ici_of_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (ha : A.PosSemidef) : spectrum ℝ A ⊆ Ici 0 := by
  rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩
  exact ha.eigenvalues_nonneg i

private theorem psd_of_spectrum_Ici {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (ha : A.IsHermitian) (hs : spectrum ℝ A ⊆ Ici 0) : A.PosSemidef := by
  rw [ha.posSemidef_iff_eigenvalues_nonneg]
  intro i
  apply hs
  rw [ha.spectrum_real_eq_range_eigenvalues]
  exact mem_range_self _

private theorem pd_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (ha : A.PosDef) : spectrum ℝ A ⊆ Ioi 0 := by
  rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩
  exact ha.eigenvalues_pos i

private theorem shift_cfc {n : Type*} [Fintype n] [DecidableEq n] {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (c : ℝ) {A : Matrix n n ℂ} (ha : A.PosSemidef) :
    cfc (fun x => f x - c) A = cfc f A - c • (1 : Matrix n n ℂ) := by
  rw [cfc_sub f (fun _ => c) A (hf.mono (spectrum_Ici_of_psd ha)) continuousOn_const,
    cfc_const c A ha.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

private theorem tropp_shifted_operator_convex {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (ho : SemidefiniteOperatorConvex f) : ch8_operatorConvexOn (Ici 0) (fun x => f x - f 0) := by
  refine ⟨convex_Ici _, ?_⟩
  intro n _ A B hA hB hAs hBs t ht h₁t
  have hA' := psd_of_spectrum_Ici hA hAs
  have hB' := psd_of_spectrum_Ici hB hBs
  have hAB : (t • A + (1 - t) • B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (add_nonneg (smul_nonneg ht hA'.nonneg) (smul_nonneg (sub_nonneg.mpr h₁t) hB'.nonneg))
  unfold ch8_matrixFunction loewnerLE
  rw [shift_cfc hf _ hAB, shift_cfc hf _ hA', shift_cfc hf _ hB']
  suffices hlo : (t • cfc f A + (1 - t) • cfc f B - cfc f (t • A + (1 - t) • B)).PosSemidef by
    convert hlo using 1
    module
  have horig := ho n A B hA' hB' t ⟨ht, h₁t⟩
  unfold QAlgorithms.Papers.Independent.Dependency50.P28.LE at horig
  simpa only [← Complex.coe_algebraMap, algebraMap_smul] using horig

private def fromBlocksHom {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ × Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_mul' p q := by
    simp [fromBlocks_multiply]
  map_zero' := fromBlocks_zero
  map_add' p q := by
    change fromBlocks (p.1 + q.1) 0 0 (p.2 + q.2) = fromBlocks p.1 0 0 p.2 + fromBlocks q.1 0 0 q.2
    rw [fromBlocks_add, zero_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change fromBlocks (c • (1 : Matrix n n ℂ)) 0 0 (c • (1 : Matrix n n ℂ)) = c • 1
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  map_star' p := by
    simp [star_eq_conjTranspose, fromBlocks_conjTranspose]

private theorem isHermitian_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (fromBlocks A 0 0 B).IsHermitian := by
  change (fromBlocks A 0 0 B)ᴴ = _
  simp [fromBlocks_conjTranspose, ha.eq, hb.eq]

private theorem psd_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  obtain ⟨a, ha'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨b, hb'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  change (fromBlocksHom (A,B)).PosSemidef
  rw [ha', hb']
  convert posSemidef_conjTranspose_mul_self (fromBlocksHom (a,b)) using 1
  change fromBlocksHom (star (a,b) * (a,b)) = _
  rw [map_mul, map_star]
  rfl

private theorem cfc_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℝ → ℝ) {A B : Matrix n n ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    cfc g (fromBlocks A 0 0 B) = fromBlocks (cfc g A) 0 0 (cfc g B) := by
  let S := spectrum ℝ A ∪ spectrum ℝ B ∪ spectrum ℝ (fromBlocks A 0 0 B)
  have hS : S.Finite := (A.finite_real_spectrum.union B.finite_real_spectrum).union
    (fromBlocks A 0 0 B).finite_real_spectrum
  let p := Lagrange.interpolate hS.toFinset id g
  have h_agree : Set.EqOn p.eval g S := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node g (fun _ _ _ _ h => h) (hS.mem_toFinset.mpr hx)
  rw [← cfc_congr (h_agree.mono (subset_union_right (s := spectrum ℝ A ∪ spectrum ℝ B))),
    ← cfc_congr (h_agree.mono (subset_union_left.trans subset_union_left)),
    ← cfc_congr (h_agree.mono (subset_union_right.trans subset_union_left)),
    cfc_polynomial _ _ (isHermitian_fromBlocks ha.1 hb.1).isSelfAdjoint,
    cfc_polynomial _ _ ha.1.isSelfAdjoint, cfc_polynomial _ _ hb.1.isSelfAdjoint]
  let φ := (fromBlocksHom (n := n)).restrictScalars ℝ
  have hm := Polynomial.aeval_algHom_apply (StarAlgHom.toAlgHom φ) (A,B) p
  have hp := Polynomial.aeval_prod_apply (A,B) p
  rw [hp] at hm
  exact hm

private def vertical {n : Type*} (K L : Matrix n n ℂ) : Matrix (n ⊕ n) n ℂ :=
  Matrix.of fun i j => Sum.elim (K · j) (L · j) i

private theorem vertical_compression {n : Type*} [Fintype n] [DecidableEq n]
    (K L A B : Matrix n n ℂ) :
    (vertical K L)ᴴ * fromBlocks A 0 0 B * vertical K L = Kᴴ * A * K + Lᴴ * B * L := by
  ext i j
  simp [vertical, mul_apply, Fintype.sum_sum_type, Finset.sum_mul]

private theorem cfc_contraction {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {g : ℝ → ℝ}
    (hg₀ : g 0 = 0) (ho : ch8_operatorConvexOn (Ici 0) g)
    {B : Matrix n n ℂ} (hB : B.PosSemidef) (K : Matrix n n ℂ) (hK : Kᴴ * K ≤ 1) :
    cfc g (Kᴴ * B * K) ≤ Kᴴ * cfc g B * K := by
  let L := CFC.sqrt (1 - Kᴴ * K)
  have hL : Lᴴ = L := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Kᴴ * K))).1.eq
  have hL₂ : L * L = 1 - Kᴴ * K := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hK)
  let V := vertical K L
  have hV : Vᴴ * V = 1 := by
    calc
      _ = Vᴴ * fromBlocks (1 : Matrix n n ℂ) 0 0 (1 : Matrix n n ℂ) * V := by simp [fromBlocks_one]
      _ = _ := by rw [vertical_compression, hL, mul_one, mul_one, hL₂]; abel
  have hd := psd_fromBlocks hB (PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  have hj := ch8_jensen_isometric_compression (Ici 0) g ho _ hd.1 (spectrum_Ici_of_psd hd) V hV
  unfold loewnerLE ch8_matrixFunction at hj
  apply Matrix.le_iff.mpr
  rw [vertical_compression, cfc_fromBlocks g hB PosSemidef.zero, vertical_compression,
    cfc_apply_zero, hg₀, map_zero] at hj
  simpa only [mul_zero, zero_mul, add_zero] using hj

private theorem left_conj_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A ≤ B) (K : Matrix n n ℂ) :
    Kᴴ * A * K ≤ Kᴴ * B * K := by
  apply Matrix.le_iff.mpr
  simpa only [mul_sub, sub_mul] using (Matrix.le_iff.mp h).conjTranspose_mul_mul_same K

private theorem sqrt_pd_data {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    let S := CFC.sqrt A
    S.IsHermitian ∧ IsUnit S ∧ S * S = A := by
  let S := CFC.sqrt A
  have hSq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSu : IsUnit S := isUnit_of_mul_isUnit_left (hSq ▸ hA.isUnit)
  exact ⟨(CFC.sqrt_nonneg A).posSemidef.isHermitian, hSu, hSq⟩

private theorem inverse_sqrt_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    Ring.inverse (CFC.sqrt A) * Ring.inverse (CFC.sqrt A) = Ring.inverse A := by
  obtain ⟨_, hS, hSq⟩ := sqrt_pd_data hA
  obtain ⟨u, hu⟩ := hS
  calc
    _ = (↑(u⁻¹ * u⁻¹) : Matrix n n ℂ) := by rw [← hu, Ring.inverse_unit, Units.val_mul]
    _ = Ring.inverse (↑(u * u) : Matrix n n ℂ) := by rw [Ring.inverse_unit, _root_.mul_inv_rev]
    _ = _ := by rw [Units.val_mul, hu, hSq]

private theorem cfc_div_zero {n : Type*} [Fintype n] [DecidableEq n] {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x => g x / x) A = Ring.inverse (CFC.sqrt A) * cfc g A * Ring.inverse (CFC.sqrt A) := by
  have hpred := hA.isHermitian.isSelfAdjoint
  have hs := pd_spectrum hA
  obtain ⟨_, hSu, _⟩ := sqrt_pd_data hA
  have hcomm : Commute (Ring.inverse (CFC.sqrt A)) (cfc g A) := by
    have hsqrt : CFC.sqrt A = cfc Real.sqrt A := by
      rw [CFC.sqrt_eq_real_sqrt A hA.posSemidef.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    obtain ⟨u, hu⟩ := hSu
    rw [← hu, Ring.inverse_unit]
    apply Commute.units_inv_left
    rw [hu, hsqrt]
    exact cfc_commute_cfc Real.sqrt g A
  have hdiv := cfc_map_div g id A (fun x hx => ne_of_gt (hs hx))
    (hg.mono (spectrum_Ici_of_psd hA.posSemidef)) continuousOn_id hpred
  change cfc (fun x => g x / x) A = _ at hdiv
  rw [hdiv, cfc_id ℝ A hpred, hcomm.eq, mul_assoc, inverse_sqrt_mul hA]

/-- The divided difference at zero of a continuous operator-convex function
is operator monotone on positive definite matrices of every finite size. -/
private theorem monotone_cfc_divided_difference_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (ho : SemidefiniteOperatorConvex f) {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    cfc (fun x => (f x - f 0) / x) A ≤ cfc (fun x => (f x - f 0) / x) B := by
  let g := fun x => f x - f 0
  have hg : ContinuousOn g (Ici 0) := hf.sub continuousOn_const
  let S := CFC.sqrt A
  let R := Ring.inverse (CFC.sqrt B)
  obtain ⟨hS, hSu, hSq⟩ := sqrt_pd_data hA
  obtain ⟨hT, hTu, hTq⟩ := sqrt_pd_data hB
  change S.IsHermitian at hS
  change IsUnit S at hSu
  change S * S = A at hSq
  have hR : R.IsHermitian := by
    exact hT.isSelfAdjoint.ringInverse
  have hRBR : R * B * R = 1 := by
    rw [← hTq, ← mul_assoc, Ring.inverse_mul_cancel _ hTu, one_mul, Ring.mul_inverse_cancel _ hTu]
  -- The contraction with `Kᴴ B K = A` implements the comparison.
  let K := R * S
  have hKstar : Kᴴ = S * R := by dsimp only [K]; rw [conjTranspose_mul, hS.eq, hR.eq]
  have hKB : Kᴴ * B * K = A := by
    rw [hKstar]
    dsimp only [K]
    calc
      _ = S * (R * B * R) * S := by noncomm_ring
      _ = A := by rw [hRBR, mul_one, hSq]
  have hK : Kᴴ * K ≤ 1 := by
    have hi : Ring.inverse B ≤ Ring.inverse A := CStarAlgebra.ringInverse_le_ringInverse hAB hA.isStrictlyPositive
    have hc := left_conj_le hi S
    rw [hS.eq, ← inverse_sqrt_mul hA, ← inverse_sqrt_mul hB] at hc
    have hunit : S * (Ring.inverse S * Ring.inverse S) * S = 1 := by
      rw [← mul_assoc, Ring.mul_inverse_cancel _ hSu, one_mul, Ring.inverse_mul_cancel _ hSu]
    calc
      Kᴴ * K = S * (R * R) * S := by rw [hKstar]; dsimp only [K]; noncomm_ring
      _ ≤ S * (Ring.inverse S * Ring.inverse S) * S := hc
      _ = 1 := hunit
  have hJ := cfc_contraction (g := g) (sub_self _) (tropp_shifted_operator_convex hf ho) hB.posSemidef K hK
  rw [hKB, hKstar] at hJ
  dsimp only [K] at hJ
  have hRI : (Ring.inverse S)ᴴ = Ring.inverse S :=
    (hS.isSelfAdjoint.ringInverse : IsSelfAdjoint (Ring.inverse S)).star_eq
  have hc := left_conj_le hJ (Ring.inverse S)
  rw [hRI] at hc
  change cfc (fun x => g x / x) A ≤ cfc (fun x => g x / x) B
  rw [cfc_div_zero hg hA, cfc_div_zero hg hB]
  have hrhs : Ring.inverse S * (S * R * cfc g B * (R * S)) * Ring.inverse S = R * cfc g B * R := by
    calc
      _ = (Ring.inverse S * S) * R * cfc g B * R * (S * Ring.inverse S) := by
        simp only [mul_assoc]
      _ = _ := by rw [Ring.inverse_mul_cancel _ hSu, Ring.mul_inverse_cancel _ hSu, one_mul, mul_one]
  rw [hrhs] at hc
  exact hc


/-! ## Concave compression of a translated matrix-monotone function -/

private abbrev Mat (n : Type*) := Matrix n n ℂ

private def positiveMatrixMonotone (g : ℝ → ℝ) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (A B : Mat n),
    A.PosDef → B.PosDef → A ≤ B → cfc g A ≤ cfc g B

private theorem cfc_affine_shift {n : Type*} [Fintype n] [DecidableEq n] (g : ℝ → ℝ)
    {A : Mat n} (hA : A.IsHermitian) (b : ℝ) :
    cfc (fun x => g (b + x)) A = cfc g (algebraMap ℝ (Mat n) b + A) := by
  have hf : ContinuousOn g ((fun x : ℝ => b + x) '' spectrum ℝ A) :=
    (A.finite_real_spectrum.image _).continuousOn g
  rw [cfc_comp' g (fun x : ℝ => b + x) A hf (by fun_prop) hA.isSelfAdjoint,
    cfc_const_add b (fun x : ℝ => x) A continuousOn_id hA.isSelfAdjoint,
    cfc_id' ℝ A hA.isSelfAdjoint]

private theorem quotient_cfc_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Mat n} (hA : A.PosDef) (g : ℝ → ℝ) :
    cfc (fun x => g x / x) A =
      Ring.inverse (CFC.sqrt A) * cfc g A * Ring.inverse (CFC.sqrt A) := by
  let R := CFC.sqrt A
  have hR : R.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hr : IsUnit R := isUnit_of_mul_isUnit_left (hRR.symm ▸ hA.isUnit)
  have hcomm : Commute (Ring.inverse R) (cfc g A) := by
    have hrepr : R = cfc Real.sqrt A := by
      change CFC.sqrt A = _
      rw [CFC.sqrt_eq_real_sqrt A hA.posSemidef.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    obtain ⟨u, hu⟩ := hr
    rw [← hu, Ring.inverse_unit]
    apply Commute.units_inv_left
    rw [hu, hrepr]
    exact cfc_commute_cfc Real.sqrt g A
  have hInv : Ring.inverse R * Ring.inverse R = Ring.inverse A := by
    obtain ⟨u, hu⟩ := hr
    calc
      _ = (↑(u⁻¹ * u⁻¹) : Mat n) := by rw [← hu, Ring.inverse_unit, Units.val_mul]
      _ = Ring.inverse (↑(u * u) : Mat n) := by rw [Ring.inverse_unit, _root_.mul_inv_rev]
      _ = _ := by rw [Units.val_mul, hu, hRR]
  have h := cfc_map_div g (fun x : ℝ => x) A (fun x hx => (hA.isStrictlyPositive.spectrum_pos hx).ne')
    (A.finite_real_spectrum.continuousOn g) continuousOn_id hA.isHermitian.isSelfAdjoint
  rw [h, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint, hcomm.eq, mul_assoc, hInv]

/-- For a matrix-monotone `k`, the function `(k(x)-k(0))/x` is matrix antitone.
This is the compression proof of the half-line Bendat–Sherman implication for
`-k`. The compression inequality for such reflected functions is supplied by
operator convexity on a bounded spectral interval. -/
private theorem quotient_antitone_from_compression {k : ℝ → ℝ}
    (hcompress : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
      (B : Mat n), B.PosDef → ∀ K : Mat n, Kᴴ * K ≤ 1 →
      Kᴴ * cfc (fun x => k x - k 0) B * K ≤ cfc (fun x => k x - k 0) (Kᴴ * B * K)) :
    positiveMatrixMonotone (fun x => -(k x - k 0) / x) := by
  intro n _ _ _ A B hA hB hAB
  let R := CFC.sqrt A
  let S := Ring.inverse (CFC.sqrt B)
  have hR : R.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hS : S.IsHermitian := ((CFC.sqrt_nonneg B).posSemidef.isHermitian.isSelfAdjoint.ringInverse)
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hBB : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hr : IsUnit R := isUnit_of_mul_isUnit_left (hRR.symm ▸ hA.isUnit)
  have hs : IsUnit (CFC.sqrt B) := isUnit_of_mul_isUnit_left (hBB.symm ▸ hB.isUnit)
  have hunit : S * B * S = 1 := by
    rw [← hBB, ← mul_assoc, Ring.inverse_mul_cancel _ hs, one_mul, Ring.mul_inverse_cancel _ hs]
  let K := S * R
  have hKa : Kᴴ = R * S := by
    dsimp only [K]
    rw [conjTranspose_mul, hR.eq, hS.eq]
  have hKB : Kᴴ * B * K = A := by
    rw [hKa]
    dsimp only [K]
    rw [show R * S * B * (S * R) = R * (S * B * S) * R by simp only [mul_assoc], hunit, mul_one, hRR]
  have inv_sq {Z : Mat n} (hZ : Z.PosDef) :
      Ring.inverse (CFC.sqrt Z) * Ring.inverse (CFC.sqrt Z) = Ring.inverse Z := by
    have hsq := CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg
    have hu := isUnit_of_mul_isUnit_left (hsq.symm ▸ hZ.isUnit)
    obtain ⟨u, hu⟩ := hu
    calc
      _ = (↑(u⁻¹ * u⁻¹) : Mat n) := by rw [← hu, Ring.inverse_unit, Units.val_mul]
      _ = Ring.inverse (↑(u * u) : Mat n) := by rw [Ring.inverse_unit, _root_.mul_inv_rev]
      _ = _ := by rw [Units.val_mul, hu, hsq]
  have hK : Kᴴ * K ≤ 1 := by
    have h := star_left_conjugate_le_conjugate (CStarAlgebra.ringInverse_le_ringInverse hAB hA.isStrictlyPositive) R
    rw [Matrix.star_eq_conjTranspose, hR.eq, ← inv_sq hA, ← inv_sq hB] at h
    calc
      Kᴴ * K = R * (S * S) * R := by rw [hKa]; dsimp only [K]; simp only [mul_assoc]
      _ ≤ R * (Ring.inverse R * Ring.inverse R) * R := h
      _ = 1 := by
        rw [← mul_assoc, Ring.mul_inverse_cancel _ hr, one_mul, Ring.inverse_mul_cancel _ hr]
  have h := hcompress n B hB K hK
  rw [hKB, hKa] at h
  dsimp only [K] at h
  have hj := star_left_conjugate_le_conjugate h (Ring.inverse R)
  rw [hR.isSelfAdjoint.ringInverse.star_eq] at hj
  rw [show Ring.inverse R * (R * S * cfc (fun x => k x - k 0) B * (S * R)) * Ring.inverse R =
      S * cfc (fun x => k x - k 0) B * S by
    calc
      _ = (Ring.inverse R * R) * S * cfc (fun x => k x - k 0) B * S * (R * Ring.inverse R) := by
        simp only [mul_assoc]
      _ = _ := by rw [Ring.inverse_mul_cancel _ hr, Ring.mul_inverse_cancel _ hr, one_mul, mul_one]] at hj
  have hneg (Z : Mat n) : cfc (fun x => -(k x - k 0) / x) Z = - cfc (fun x => (k x - k 0) / x) Z := by
    rw [← cfc_neg]
    simp_rw [neg_div]
  rw [hneg, hneg, neg_le_neg_iff, quotient_cfc_mul hA, quotient_cfc_mul hB]
  exact hj




/-- Compressing an intertwining identity through functional calculus. -/
private theorem cfc_isometry_intertwine {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Mat m} {B : Mat n} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (V : Matrix m n ℂ) (hV : Vᴴ * V = 1)
    (h : A * V = V * B) (g : ℝ → ℝ) : Vᴴ * cfc g A * V = cfc g B := by
  let S := spectrum ℝ A ∪ spectrum ℝ B
  have hS : S.Finite := A.finite_real_spectrum.union B.finite_real_spectrum
  let P := Lagrange.interpolate hS.toFinset id g
  have hP : EqOn P.eval g S := fun _ hx =>
    Lagrange.eval_interpolate_at_node g (fun _ _ _ _ h' => h') (hS.mem_toFinset.mpr hx)
  rw [← cfc_congr (hP.mono subset_union_left), ← cfc_congr (hP.mono subset_union_right),
    cfc_polynomial _ _ hA.isSelfAdjoint, cfc_polynomial _ _ hB.isSelfAdjoint]
  have hpow (k : ℕ) : A ^ k * V = V * B ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' A, pow_succ' B, Matrix.mul_assoc, ih, ← Matrix.mul_assoc A V, h, Matrix.mul_assoc]
  suffices ha : Polynomial.aeval A P * V = V * Polynomial.aeval B P by
    rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hV, one_mul]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow]

/-- A Schur-complement bound for a positive matrix and an isometric corner. -/
private theorem corner_majorant {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Mat m} (hA : A.IsHermitian)
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) {r : ℝ} (hr : 0 < r) :
    ∃ D : Mat m, A ≤ D ∧ D * V = V * (Vᴴ * A * V + r ^ 2 • 1) := by
  let P := V * Vᴴ
  let Q := 1 - P
  have hP : Pᴴ = P := by simp [P, conjTranspose_mul]
  have hQ : Qᴴ = Q := by simp [Q, hP]
  have hPP : P * P = P := by
    dsimp only [P]
    rw [Matrix.mul_assoc V Vᴴ, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have hPV : P * V = V := by dsimp only [P]; rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hQV : Q * V = 0 := by rw [show Q = 1 - P by rfl, Matrix.sub_mul, Matrix.one_mul, hPV, sub_self]
  let C := A + (r⁻¹ ^ 2) • (A * P * A)
  have hC : C.IsHermitian := by
    change Cᴴ = C
    simp [C, conjTranspose_mul, hP, hA.eq, mul_assoc, conjTranspose_smul]
  let c := ‖C‖
  let D := P * A * P + r ^ 2 • P + c • Q
  refine ⟨D, Matrix.le_iff.mpr ?_, ?_⟩
  · let E := r • P - r⁻¹ • (P * A * Q)
    have heq : D - A = Eᴴ * E + Qᴴ * (c • 1 - C) * Q := by
      have hs : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have hea : Eᴴ = r • P - r⁻¹ • (Q * A * P) := by
        simp [E, conjTranspose_smul, conjTranspose_mul, hP, hQ, hA.eq, mul_assoc]
      rw [hea, hQ]
      dsimp only [D, E, C]
      simp only [sub_mul, mul_sub, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hs, mul_comm r⁻¹ r, one_smul, mul_one, ← pow_two r,
        ← pow_two r⁻¹, mul_assoc, hPP]
      rw [show Q * (A * (P * (P * (A * Q)))) = Q * (A * (P * (A * Q))) by
        simp only [← Matrix.mul_assoc P P, hPP]]
      simp only [Q]
      simp only [mul_sub, sub_mul, one_mul, mul_one, smul_sub, ← Matrix.mul_assoc P P, hPP]
      abel
    rw [heq]
    apply Matrix.nonneg_iff_posSemidef.mp
    refine add_nonneg (posSemidef_conjTranspose_mul_self E).nonneg ?_
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    apply Matrix.nonneg_iff_posSemidef.mp
    rw [← Algebra.algebraMap_eq_smul_one]
    exact sub_nonneg.mpr hC.isSelfAdjoint.le_algebraMap_norm_self
  · dsimp only [D]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hQV, smul_zero, add_zero,
      Matrix.mul_assoc (P * A), hPV, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    congr 1
    dsimp only [P]
    simp only [Matrix.mul_assoc]

private theorem cfc_shift_right_tendsto {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {k : ℝ → ℝ} (hk : ContinuousOn k (Ici 0)) {B : Mat n} (hB : B.PosSemidef) :
    Tendsto (fun r : ℝ => cfc k (B + r ^ 2 • 1)) (𝓝[>] 0) (𝓝 (cfc k B)) := by
  let C := fun r : ℝ => B + r ^ 2 • (1 : Mat n)
  have hC (r : ℝ) : (C r).PosSemidef :=
    (add_nonneg hB.nonneg (smul_nonneg (sq_nonneg r) zero_le_one)).posSemidef
  have hc : ContinuousOn (fun r => cfc k (C r)) (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.cfc' (s := Icc 0 (‖B‖ + 1)) isCompact_Icc k (by dsimp [C]; fun_prop)
      ?_ (fun r _ => (hC r).isHermitian.isSelfAdjoint) (hk.mono Icc_subset_Ici_self)
    intro r hr x hx
    have hx₀ := spectrum_Ici_of_psd (hC r) hx
    refine ⟨hx₀, ?_⟩
    calc
      x = ‖x‖ := (Real.norm_of_nonneg hx₀).symm
      _ ≤ ‖C r‖ := spectrum.norm_le_norm_of_mem hx
      _ ≤ ‖B‖ + 1 := by
        apply (norm_add_le _ _).trans
        rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg r)]
        gcongr
        nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  have hlim := (hc 0 (by simp)).tendsto
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    change 𝓝[>] (0 : ℝ) ≤ 𝓝 0 ⊓ 𝓟 (Icc 0 1)
    rw [le_inf_iff]
    exact ⟨nhdsWithin_le_nhds, le_principal_iff.mpr (by
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (gt_mem_nhds zero_lt_one)]
        with x hx hx'; exact ⟨le_of_lt hx, hx'.le⟩)⟩
  simpa [C] using hlim.mono_left hle

private theorem cfc_isometric_concave {k : ℝ → ℝ} (hk : ContinuousOn k (Ici 0))
    (hm : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (A B : Mat n),
      A.PosSemidef → B.PosSemidef → A ≤ B → cfc k A ≤ cfc k B)
    {m n : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Mat m} (hA : A.PosSemidef) (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    Vᴴ * cfc k A * V ≤ cfc k (Vᴴ * A * V) := by
  have hc := cfc_shift_right_tendsto hk (hA.conjTranspose_mul_mul_same V)
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => Vᴴ * cfc k A * V) tendsto_const_nhds hc
  filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin] with r hr
  obtain ⟨D, hAD, hD⟩ := corner_majorant hA.isHermitian V hV hr
  have hD₀ := (hA.nonneg.trans hAD).posSemidef
  have hB := (add_nonneg (hA.conjTranspose_mul_mul_same V).nonneg
    (smul_nonneg (sq_nonneg r) (zero_le_one : 0 ≤ (1 : Mat n)))).posSemidef
  rw [← cfc_isometry_intertwine hD₀.isHermitian hB.isHermitian V hV hD k]
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using
    ((Matrix.le_iff.mp (hm m A D hA hD₀ hAD)).conjTranspose_mul_mul_same V)

private theorem cfc_contraction_concave {k : ℝ → ℝ} (hk : ContinuousOn k (Ici 0))
    (hzero : k 0 = 0)
    (hm : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (A B : Mat n),
      A.PosSemidef → B.PosSemidef → A ≤ B → cfc k A ≤ cfc k B)
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (B : Mat n) (hB : B.PosDef) (K : Mat n) (hK : Kᴴ * K ≤ 1) :
    Kᴴ * cfc k B * K ≤ cfc k (Kᴴ * B * K) := by
  let L := CFC.sqrt (1 - Kᴴ * K)
  have hL : Lᴴ = L := (CFC.sqrt_nonneg (1 - Kᴴ * K)).posSemidef.isHermitian.eq
  have hL₂ : L * L = 1 - Kᴴ * K := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hK)
  let V := vertical K L
  have hV : Vᴴ * V = 1 := by
    calc
      _ = Vᴴ * fromBlocks (1 : Mat n) 0 0 (1 : Mat n) * V := by simp [fromBlocks_one]
      _ = _ := by rw [vertical_compression, hL, mul_one, mul_one, hL₂]; abel
  have hd := psd_fromBlocks hB.posSemidef (PosSemidef.zero : (0 : Mat n).PosSemidef)
  have hj := cfc_isometric_concave hk hm hd V hV
  rw [vertical_compression, cfc_fromBlocks k hB.posSemidef PosSemidef.zero, vertical_compression,
    cfc_apply_zero, hzero, map_zero] at hj
  simpa only [mul_zero, zero_mul, add_zero] using hj

set_option maxHeartbeats 1000000 in
private theorem monotone_shifted_at_zero {g : ℝ → ℝ} (hg : positiveMatrixMonotone g) (z : ℝ) (hz : 0 < z) :
    ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (A B : Mat n),
      A.PosSemidef → B.PosSemidef → A ≤ B → cfc (fun x => g (z + x) - g z) A ≤
        cfc (fun x => g (z + x) - g z) B := by
  intro n _ _ _ A B hA hB hAB
  have hp (C : Mat n) (hC : C.PosSemidef) : ((algebraMap ℝ (Mat n)) z + C).PosDef := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.PosDef.one.smul hz).add_posSemidef hC
  have he (C : Mat n) (hC : C.PosSemidef) : cfc (fun x => g (z + x) - g z) C =
      cfc g ((algebraMap ℝ (Mat n)) z + C) - (algebraMap ℝ (Mat n)) (g z) := by
    rw [cfc_sub _ _ C (C.finite_real_spectrum.continuousOn _) continuousOn_const,
      cfc_const _ C hC.isHermitian.isSelfAdjoint, cfc_affine_shift g hC.isHermitian]
  rw [he _ hA, he _ hB]
  exact sub_le_sub_right (hg n _ _ (hp _ hA) (hp _ hB) (add_le_add_right hAB _)) _

private theorem shifted_negative_quotient_monotone {g : ℝ → ℝ} (hg : positiveMatrixMonotone g)
    (hc : ContinuousOn g (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    positiveMatrixMonotone (fun x => -(g (z + x) - g z) / x) := by
  let k : ℝ → ℝ := fun x => g (z + x) - g z
  have h0 : k 0 = 0 := by simp [k]
  have hk : ContinuousOn k (Ici 0) :=
    (hc.comp (by fun_prop) (fun x hx => add_pos_of_pos_of_nonneg hz hx)).sub continuousOn_const
  change positiveMatrixMonotone (fun x => -k x / x)
  refine (show (fun x => -(k x - k 0) / x) = (fun x => -k x / x) by simp [h0]) ▸
    quotient_antitone_from_compression (k := k) ?_
  intro n instF instD instN B hB K hK
  simpa only [h0, sub_zero] using
    cfc_contraction_concave hk h0 (monotone_shifted_at_zero hg z hz) B hB K hK



/-! ## Finite positive resolvent interpolation -/

private def qform {n : Type*} [Fintype n] (A : Mat n) (v : n → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

private theorem qform_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {T : Mat n} (hT : T.IsHermitian) (f : ℝ → ℝ) (v : n → ℂ) :
    qform (cfc f T) v = ∑ i, f (hT.eigenvalues i) *
      Complex.normSq ((hT.eigenvectorUnitary.valᴴ *ᵥ v) i) := by
  unfold qform
  rw [hT.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.star_eq_conjTranspose, mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  have ht : star v ᵥ* hT.eigenvectorUnitary.val = star (hT.eigenvectorUnitary.valᴴ *ᵥ v) := by
    rw [mulVec_conjTranspose, star_star]
  rw [ht]
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star ((↑hT.eigenvectorUnitary)ᴴ *ᵥ v) i *
      ((f (hT.eigenvalues i) : ℂ) * (((↑hT.eigenvectorUnitary)ᴴ *ᵥ v) i))).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem denominator_pos {x : ℝ} (hx : 0 < x) (s : I) : 0 < 1 + (x - 1) * (s : ℝ) := by
  by_cases h : 1 ≤ x
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (unitInterval.nonneg s)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (unitInterval.one_minus_nonneg s)]

/-- A positive contraction pencil and a representing vector give a finite
positive measure on the unit interval via the spectral theorem. -/
private theorem exists_measure_of_resolvent_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (T : Mat n) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1) (v : n → ℂ) :
    ∃ ρ : FiniteMeasure I, ∀ x > 0,
      (∫ s, (1 + (x - 1) * (s : ℝ))⁻¹ ∂(ρ : Measure I)) =
        qform (Ring.inverse (1 + (x - 1) • T)) v := by
  let hT : T.IsHermitian := hT₀.posSemidef.isHermitian
  let s (i : n) : I := ⟨hT.eigenvalues i, by
    have hm := hT.eigenvalues_mem_spectrum_real i
    refine ⟨spectrum_nonneg_of_nonneg hT₀ hm, ?_⟩
    exact (le_algebraMap_iff_spectrum_le (R := ℝ) (r := 1) hT.isSelfAdjoint).mp (by simpa) _ hm⟩
  let w (i : n) := ENNReal.ofReal (Complex.normSq ((hT.eigenvectorUnitary.valᴴ *ᵥ v) i))
  let μ := ∑ i, w i • Measure.dirac (s i)
  have hfinite : IsFiniteMeasure μ := by
    have (i : n) : IsFiniteMeasure (w i • Measure.dirac (s i)) := by
      constructor
      simp [w, Measure.smul_apply]
    dsimp only [μ]
    infer_instance
  refine ⟨⟨μ, hfinite⟩, ?_⟩
  intro x hx
  have hden (y : ℝ) (hy : y ∈ spectrum ℝ T) : 1 + (x - 1) * y ≠ 0 := by
    rw [hT.spectrum_real_eq_range_eigenvalues] at hy
    obtain ⟨i, rfl⟩ := hy
    exact (denominator_pos hx (s i)).ne'
  have hcalc : (∫ t, (1 + (x - 1) * (t : ℝ))⁻¹ ∂μ) =
      ∑ i, (1 + (x - 1) * (s i : ℝ))⁻¹ * Complex.normSq ((hT.eigenvectorUnitary.valᴴ *ᵥ v) i) := by
    dsimp only [μ]
    rw [integral_finsetSum_measure]
    · simp only [integral_smul_measure, integral_dirac, w, ENNReal.toReal_ofReal (Complex.normSq_nonneg _),
        smul_eq_mul, mul_comm]
    · intro i _
      apply Integrable.smul_measure
      · exact integrable_dirac (by simp)
      · exact ENNReal.ofReal_ne_top
  change (∫ t, (1 + (x - 1) * (t : ℝ))⁻¹ ∂μ) = _
  have hfun := cfc_inv (fun y : ℝ => 1 + (x - 1) * y) T hden (by fun_prop) hT.isSelfAdjoint
  have hc₁ : ContinuousOn (fun y : ℝ => (x - 1) * y) (spectrum ℝ T) := by fun_prop
  rw [cfc_const_add 1 _ T hc₁ hT.isSelfAdjoint,
    cfc_const_mul (x - 1) (fun y : ℝ => y) T continuousOn_id,
    cfc_id' ℝ T hT.isSelfAdjoint, map_one] at hfun
  rw [← hfun, qform_spectral hT, hcalc]

private theorem inverse_perturbation_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (T : Mat n) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1) {x : ℝ} (hx : 0 < x) :
    IsUnit (1 + (x - 1) • T) := by
  have hT := hT₀.posSemidef.isHermitian.isSelfAdjoint
  have hspec : ∀ y ∈ spectrum ℝ T, y ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨spectrum_nonneg_of_nonneg hT₀ hy,
      (le_algebraMap_iff_spectrum_le (R := ℝ) (r := 1) hT).mp (by simpa) y hy⟩
  have hcont : ContinuousOn (fun y : ℝ => (x - 1) * y) (spectrum ℝ T) := by fun_prop
  have hpos : IsStrictlyPositive (cfc (fun y : ℝ => 1 + (x - 1) * y) T) :=
    (cfc_isStrictlyPositive_iff _ _ (by fun_prop) hT).mpr fun y hy => denominator_pos hx ⟨y, hspec y hy⟩
  rw [cfc_const_add _ _ T hcont hT, map_one, cfc_const_mul (x - 1) (fun y : ℝ => y) T continuousOn_id, cfc_id' ℝ T hT] at hpos
  exact hpos.isUnit


/-- Add the kernel projection to a positive matrix to obtain an invertible matrix. -/
private theorem exists_kernel_projection {n : Type*} [Fintype n] [DecidableEq n]
    {B : Mat n} (hB : 0 ≤ B) :
    ∃ P : Mat n, 0 ≤ P ∧ P * P = P ∧ B * P = 0 ∧ IsUnit (B + P) := by
  classical
  let p : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  let P := cfc p B
  have hp := B.finite_real_spectrum.continuousOn p
  have hsa := hB.posSemidef.isHermitian.isSelfAdjoint
  have h0 : 0 ≤ P := cfc_nonneg (fun x _ => by simp [p, apply_ite])
  refine ⟨P, h0, ?_, ?_, ?_⟩
  · rw [← cfc_mul p p B hp hp]
    apply cfc_congr
    intro x _
    dsimp [p]
    split <;> simp
  · rw [← cfc_id' ℝ B hsa, ← cfc_mul (fun x : ℝ => x) p B continuousOn_id hp]
    rw [← cfc_zero (R := ℝ) B]
    apply cfc_congr
    intro x _
    dsimp [p]
    split <;> simp_all
  · have hpos : IsStrictlyPositive (cfc (fun x => x + p x) B) := by
      apply (cfc_isStrictlyPositive_iff _ _ (continuousOn_id.add hp) hsa).mpr
      intro x hx
      have hn := spectrum_nonneg_of_nonneg hB hx
      by_cases he : x = 0
      · simp [he, p]
      · simpa [p, he] using lt_of_le_of_ne hn (Ne.symm he)
    rw [cfc_add B (fun x : ℝ => x) p continuousOn_id hp, cfc_id' ℝ B hsa] at hpos
    exact hpos.isUnit

private theorem mul_projection_eq_zero_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B P : Mat n} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hz : B * P = 0) : A * P = 0 := by
  let R := CFC.sqrt A
  have hR : R.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA
  have h : star (R * P) * (R * P) = 0 := by
    rw [star_mul, hR.isSelfAdjoint.star_eq]
    rw [← mul_assoc (star P * R) R, mul_assoc (star P) R R, hRR]
    have hl := star_left_conjugate_le_conjugate hAB P
    rw [mul_assoc (star P) B P, hz, mul_zero] at hl
    exact le_antisymm hl (star_left_conjugate_nonneg hA _)
  have hRP := (CStarRing.star_mul_self_eq_zero_iff (R * P)).mp h
  rw [← hRR, mul_assoc, hRP, mul_zero]

/-- Finite positive resolvent interpolation, allowing a singular pencil. -/
private theorem finite_interpolation_of_psd_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (x d : n → ℝ) (hx : ∀ i, 0 < x i)
    (L M : Mat n) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hrel : ∀ i j, M i j = (d i : ℂ) - ((x j : ℝ) : ℂ) * L i j) :
    ∃ ρ : FiniteMeasure I, ∀ i,
      d i = ∫ s, (1 + (x i - 1) * (s : ℝ))⁻¹ ∂(ρ : Measure I) := by
  obtain ⟨P, hP₀, hPP, hproj, hB⟩ := exists_kernel_projection (add_nonneg hL hM)
  have hP := hP₀.posSemidef.isHermitian
  have hLP := mul_projection_eq_zero_of_le hL (le_add_of_nonneg_right hM) hproj
  have hMP := mul_projection_eq_zero_of_le hM (le_add_of_nonneg_left hL) hproj
  let N := M + P
  let B := L + N
  have hN : 0 ≤ N := add_nonneg hM hP₀
  rw [add_assoc] at hB
  let R := CFC.sqrt B
  let S := Ring.inverse R
  have hR : R.IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self B (add_nonneg hL hN)
  change IsUnit B at hB
  have hRu : IsUnit R := isUnit_of_mul_isUnit_left (hRR.symm ▸ hB)
  have hS : S.IsHermitian := hR.isSelfAdjoint.ringInverse
  have hSR : S * R = 1 := Ring.inverse_mul_cancel R hRu
  have hRS : R * S = 1 := Ring.mul_inverse_cancel R hRu
  let T := S * L * S
  have hT₀ : 0 ≤ T := by
    change 0 ≤ S * L * S
    nth_rw 2 [← hS.eq]
    exact (hL.posSemidef.mul_mul_conjTranspose_same S).nonneg
  have hT₁ : T ≤ 1 := by
    apply Matrix.le_iff.mpr
    have hsub : 1 - T = S * N * S := by
      unfold T
      have heq : S * (L + N) * S = 1 := by
        change S * B * S = 1
        rw [← hRR, ← mul_assoc, hSR, one_mul, hRS]
      rw [mul_add, add_mul] at heq
      rw [← heq, add_sub_cancel_left]
    rw [hsub]
    nth_rw 2 [← hS.eq]
    exact hN.posSemidef.mul_mul_conjTranspose_same S
  let c : n → ℂ := fun j => d j
  let v := S *ᵥ c
  obtain ⟨ρ, hρ⟩ := exists_measure_of_resolvent_pencil T hT₀ hT₁ v
  refine ⟨ρ, fun i => ?_⟩
  have hentry (i : n) : (M + x i • L) *ᵥ Pi.single i 1 = c := by
    ext j
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply, hrel j i, Complex.real_smul]
    unfold c
    ring
  let Z : Mat n := 1 - P
  have hZ : Z.IsHermitian := by
    change (1 - P)ᴴ = 1 - P
    simp [hP.eq]
  have hcancel (i : n) : (N + x i • L) * Z = M + x i • L := by
    dsimp only [Z, N]
    simp only [mul_sub, add_mul, mul_one, Matrix.smul_mul, hMP, hLP, smul_zero, add_zero, hPP]
    abel
  have hcol : (1 + (x i - 1) • T) *ᵥ (R *ᵥ (Z *ᵥ Pi.single i 1)) = v := by
    have he : (1 + (x i - 1) • T) * R = S * (N + x i • L) := by
      rw [add_mul, one_mul, smul_mul_assoc, show T * R = S * L by
        unfold T
        rw [mul_assoc (S * L), hSR, mul_one], sub_smul, one_smul, mul_add, mul_smul_comm]
      have h := congrArg (fun X => S * X) hRR
      change S * (R * R) = S * (L + N) at h
      rw [← mul_assoc, hSR, one_mul, mul_add] at h
      rw [h]
      abel
    rw [Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec, Matrix.mul_assoc, hcancel, ← Matrix.mulVec_mulVec, hentry]
  have hex : Ring.inverse (1 + (x i - 1) • T) *ᵥ v = R *ᵥ (Z *ᵥ Pi.single i 1) := by
    rw [← hcol, Matrix.mulVec_mulVec,
      Ring.inverse_mul_cancel _ (inverse_perturbation_pencil T hT₀ hT₁ (hx i)), Matrix.one_mulVec]
  rw [hρ _ (hx i), qform, hex, dotProduct_mulVec]
  have hv : star v ᵥ* R = star c := by
    rw [← conjTranspose_conjTranspose R, vecMul_conjTranspose, star_star]
    rw [hR.eq]
    change star (R *ᵥ (S *ᵥ c)) = _
    rw [mulVec_mulVec, hRS, one_mulVec]
  have hZc : Z *ᵥ c = c := by
    have hh (Y : Mat n) (hY : Y.IsHermitian) (hYP : Y * P = 0) : P * Y = 0 := by
      have h := congrArg Matrix.conjTranspose hYP
      simpa only [conjTranspose_mul, hP.eq, hY.eq, conjTranspose_zero] using h
    rw [← hentry i, Matrix.mulVec_mulVec]
    congr 1
    dsimp only [Z]
    rw [sub_mul, one_mul, mul_add, Matrix.mul_smul, hh M hM.posSemidef.isHermitian hMP,
      hh L hL.posSemidef.isHermitian hLP, smul_zero, add_zero, sub_zero]
  have hcv : star c ᵥ* Z = star c := by
    rw [← conjTranspose_conjTranspose Z, vecMul_conjTranspose, star_star, hZ.eq, hZc]
  rw [hv, dotProduct_mulVec, hcv]
  simp [c, dotProduct, Pi.single_apply]



/-! ## Positivity of Löwner matrices -/

private def realDiagonal {n : Type*} [DecidableEq n] (x : n → ℝ) : Matrix n n ℂ :=
  diagonal (Complex.ofReal ∘ x)

private theorem finite_hermite_interpolation {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) (hx : Function.Injective x) (f : ℝ → ℝ) :
    ∃ P : ℝ[X], ∀ i, P.eval (x i) = f (x i) ∧ P.derivative.eval (x i) = deriv f (x i) := by
  let P := Lagrange.interpolate Finset.univ x (f ∘ x)
  let Q := ∏ i, (X - C (x i))
  have hQeval (i : n) : Q.eval (x i) = 0 := by
    unfold Q
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hQderiv (i : n) : Q.derivative.eval (x i) ≠ 0 := by
    let R := ∏ j ∈ Finset.univ.erase i, (X - C (x j))
    have hfac : (X - C (x i)) * R = Q := by
      unfold Q R
      exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    rw [← hfac, derivative_mul, eval_add, eval_mul, eval_mul]
    simpa [R, eval_prod, Finset.prod_ne_zero_iff] using
      (show ∀ j : n, j ≠ i → x i - x j ≠ 0 from fun j hj => sub_ne_zero.mpr (hx.ne hj.symm))
  let R := Lagrange.interpolate Finset.univ x
    (fun i => (deriv f (x i) - P.derivative.eval (x i)) / Q.derivative.eval (x i))
  refine ⟨P + Q * R, fun i => ?_⟩
  have hP : P.eval (x i) = f (x i) := Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)
  have hR : R.eval (x i) = _ := Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)
  constructor
  · rw [eval_add, eval_mul, hP, hQeval, zero_mul, add_zero]
  · rw [derivative_add, derivative_mul, eval_add, eval_add, eval_mul, eval_mul, hQeval, zero_mul,
      add_zero, hR, mul_div_cancel₀ _ (hQderiv i)]
    ring

private theorem spectrum_realDiagonal {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) :
    spectrum ℝ (realDiagonal x) = range x := by
  ext y
  rw [← spectrum.algebraMap_mem_iff ℂ]
  simp [realDiagonal, spectrum_diagonal, eq_comm]

private theorem cfc_realDiagonal {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) (f : ℝ → ℝ) :
    cfc f (realDiagonal x) = realDiagonal (f ∘ x) := by
  let S := spectrum ℝ (realDiagonal x)
  have hS : S.Finite := (realDiagonal x).finite_real_spectrum
  let P := Lagrange.interpolate hS.toFinset id f
  have hP : EqOn P.eval f S := by
    intro y hy
    exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) (hS.mem_toFinset.mpr hy)
  have hq : IsSelfAdjoint (realDiagonal x) := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  rw [← cfc_congr hP, cfc_polynomial _ _ hq]
  let Φ : (n → ℂ) →ₐ[ℝ] Matrix n n ℂ := diagonalAlgHom ℝ
  have hdiag := Polynomial.aeval_algHom_apply Φ (Complex.ofReal ∘ x) P
  change Polynomial.aeval (realDiagonal x) P = _ at hdiag
  rw [hdiag, Polynomial.aeval_pi_apply]
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext i
  have hi : x i ∈ S := by
    change x i ∈ spectrum ℝ (realDiagonal x)
    rw [spectrum_realDiagonal]
    exact mem_range_self i
  change Polynomial.aeval ((x i : ℝ) : ℂ) P = ((f (x i) : ℝ) : ℂ)
  rw [← hP hi]
  exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℝ ℂ) (x i) P).trans
    (by rfl)

private theorem spectrum_near_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) (B : Matrix n n ℂ) {y : ℝ} (hy : y ∈ spectrum ℝ B) :
    ∃ i, ‖y - x i‖ ≤ ‖B - realDiagonal x‖ := by
  classical
  by_contra! h
  let E := B - realDiagonal x
  let A := Matrix.diagonal (fun i => ((y - x i : ℝ) : ℂ))
  let J := Matrix.diagonal (fun i => ((y - x i : ℝ) : ℂ)⁻¹)
  have hn (i : n) : ((y - x i : ℝ) : ℂ) ≠ 0 := by
    have hpos := (norm_nonneg E).trans_lt (h i)
    exact_mod_cast (norm_pos_iff.mp hpos)
  have hAJ : A * J = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hn i)
  have hAnorm : ‖J‖ * ‖E‖ < 1 := by
    rcases isEmpty_or_nonempty n with hempty | hnonempty
    · simp [Subsingleton.elim J 0]
    · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
        (fun i => ‖(((y - x i : ℝ) : ℂ))⁻¹‖) Finset.univ_nonempty
      have hbound : ‖J‖ ≤ ‖(((y - x i : ℝ) : ℂ))⁻¹‖ := by
        rw [show J = Matrix.diagonal (fun j => ((y - x j : ℝ) : ℂ)⁻¹) from rfl,
          l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        exact hi j (Finset.mem_univ j)
      have hi' : ‖(((y - x i : ℝ) : ℂ))⁻¹‖ * ‖E‖ < 1 := by
        rw [norm_inv, Complex.norm_real, inv_mul_eq_div]
        exact (div_lt_one ((norm_nonneg E).trans_lt (h i))).mpr (h i)
      exact (mul_le_mul_of_nonneg_right hbound (norm_nonneg E)).trans_lt hi'
  have hu : IsUnit (1 - J * E) := isUnit_one_sub_of_norm_lt_one
    ((norm_mul_le J E).trans_lt hAnorm)
  have hA : IsUnit A := IsUnit.of_mul_eq_one J hAJ
  have hsub : (algebraMap ℝ (Matrix n n ℂ)) y - B = A * (1 - J * E) := by
    rw [mul_sub, mul_one, ← mul_assoc, hAJ, one_mul, Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [A, E, realDiagonal, Algebra.smul_def, Matrix.algebraMap_eq_diagonal]
    · simp [A, E, realDiagonal, Matrix.smul_apply, hij]
  apply hy
  change IsUnit ((algebraMap ℝ (Matrix n n ℂ)) y - B)
  rw [hsub]
  exact hA.mul hu

private theorem cfc_remainder_slope {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) (H : Matrix n n ℂ) {r : ℝ → ℝ}
    (hr : ∀ i, r (x i) = 0) (hd : ∀ i, HasDerivAt r 0 (x i)) :
    Tendsto (fun t : ℝ => t⁻¹ • cfc r (realDiagonal x + t • H)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let C := max ‖H‖ 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hHC : ‖H‖ ≤ C := le_max_left _ _
  have hεC : 0 < ε / (2 * C) := div_pos hε (by positivity)
  have hlocal (i : n) : ∃ δ > 0, ∀ y : ℝ, ‖y - x i‖ < δ → ‖r y‖ ≤ ε / (2 * C) * ‖y - x i‖ := by
    have ht := hasDerivAt_iff_tendsto.mp (hd i)
    simp only [hr i, sub_zero, smul_zero] at ht
    have hsmall := ht.eventually (gt_mem_nhds hεC)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hsmall
    refine ⟨δ, hδ, fun y hy => ?_⟩
    by_cases hyx : y = x i
    · simp [hyx, hr i]
    · have hne : 0 < ‖y - x i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hle := hδ' (show dist y (x i) < δ by simpa only [dist_eq_norm] using hy)
      rw [inv_mul_eq_div] at hle
      exact ((div_lt_iff₀ hne).mp hle).le
  choose δ hδ hlocal using hlocal
  have hsmall (i : n) : ∀ᶠ t : ℝ in 𝓝[>] 0, t * C < δ i := by
    have hc : ContinuousAt (fun t : ℝ => t * C) 0 := by fun_prop
    exact (hc.tendsto.eventually (gt_mem_nhds (by simpa using hδ i))).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp, Filter.eventually_all.mpr hsmall] with t ht hsmall'
  have hnorm : ‖cfc r (realDiagonal x + t • H)‖ ≤ (ε / 2) * t := by
    apply norm_cfc_le (by positivity)
    intro y hy
    obtain ⟨i, hi⟩ := spectrum_near_diagonal x (realDiagonal x + t • H) hy
    have hpert : ‖realDiagonal x + t • H - realDiagonal x‖ ≤ t * C := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left hHC ht.le
    have hyi := hi.trans hpert
    exact (hlocal i y (hyi.trans_lt (hsmall' i))).trans
      ((mul_le_mul_of_nonneg_left hyi hεC.le).trans_eq (by field_simp))
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div,
    Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht.le)]
  apply (div_lt_iff₀ ht).mpr
  exact hnorm.trans_lt (by nlinarith)

private def perturbationDerivative {n : Type*} [Fintype n] [DecidableEq n]
    (D H : Matrix n n ℂ) (P : ℝ[X]) : Matrix n n ℂ :=
  ∑ k ∈ P.support, P.coeff k • ∑ l ∈ Finset.range k, D ^ l * H * D ^ (k - 1 - l)

private theorem hasDerivAt_pow_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    (D H : Matrix n n ℂ) (k : ℕ) : HasDerivAt (fun t : ℝ => (D + t • H) ^ k)
      (∑ l ∈ Finset.range k, D ^ l * H * D ^ (k - 1 - l)) 0 := by
  induction k with
  | zero => simpa using hasDerivAt_const (x := (0 : ℝ)) (1 : Matrix n n ℂ)
  | succ k hk =>
    have hlin : HasDerivAt (fun t : ℝ => D + t • H) H 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add D
    have h := hk.mul hlin
    simp only [zero_smul, add_zero] at h
    simp_rw [pow_succ] at ⊢
    rw [Finset.sum_range_succ]
    have hsum : (∑ l ∈ Finset.range k, D ^ l * H * D ^ (k + 1 - 1 - l)) =
        (∑ l ∈ Finset.range k, D ^ l * H * D ^ (k - 1 - l)) * D := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      have heq : k + 1 - 1 - l = (k - 1 - l) + 1 := by omega
      rw [heq, pow_succ, ← mul_assoc]
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    exact h

private theorem polynomial_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    (D H : Matrix n n ℂ) (P : ℝ[X]) :
    Tendsto (fun t : ℝ => t⁻¹ • (P.aeval (D + t • H) - P.aeval D)) (𝓝[>] 0)
      (𝓝 (perturbationDerivative D H P)) := by
  have h : HasDerivAt (fun t : ℝ => P.aeval (D + t • H)) (perturbationDerivative D H P) 0 := by
    unfold perturbationDerivative
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, ← Algebra.smul_def]
    exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow_perturbation D H i).const_smul (P.coeff i))
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ hx => (ne_of_gt hx)))
  have hslope := funext (slope_def_module (fun t : ℝ => P.aeval (D + t • H)) 0)
  rw [hslope] at ht
  simpa only [sub_zero, zero_smul, add_zero] using ht

private theorem cfc_divided_difference_limit {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) (hx : Function.Injective x) {f : ℝ → ℝ} (hf : ∀ i, DifferentiableAt ℝ f (x i))
    (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ P : ℝ[X],
      (∀ i, P.eval (x i) = f (x i) ∧ P.derivative.eval (x i) = deriv f (x i)) ∧
      Tendsto (fun t : ℝ => t⁻¹ • (cfc f (realDiagonal x + t • H) - cfc f (realDiagonal x)))
        (𝓝[>] 0) (𝓝 (perturbationDerivative (realDiagonal x) H P)) := by
  obtain ⟨P, hP⟩ := finite_hermite_interpolation x hx f
  let r := fun y => f y - P.eval y
  have hr (i : n) : r (x i) = 0 := sub_eq_zero.mpr (hP i).1.symm
  have hdr (i : n) : HasDerivAt r 0 (x i) := by
    have hder := (hf i).hasDerivAt.sub (P.hasDerivAt (x i))
    rwa [(hP i).2, sub_self] at hder
  have hz : cfc r (realDiagonal x) = 0 := by
    rw [cfc_realDiagonal]
    simp [realDiagonal, Function.comp_def, hr]
  have hD : IsSelfAdjoint (realDiagonal x) := by
    exact (isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal (x i))).isSelfAdjoint
  have hEr (t : ℝ) : IsSelfAdjoint (realDiagonal x + t • H) := hD.add ((IsSelfAdjoint.all t).smul hH.isSelfAdjoint)
  refine ⟨P, hP, ?_⟩
  have hlim := (polynomial_perturbation (realDiagonal x) H P).add (cfc_remainder_slope x H hr hdr)
  rw [add_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  have hrew (A : Matrix n n ℂ) (hA : IsSelfAdjoint A) : cfc f A = P.aeval A + cfc r A := by
    have hc : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
    dsimp only [r]
    rw [cfc_sub _ _ _ hc P.continuous.continuousOn, cfc_polynomial _ _ hA]
    abel
  dsimp only
  rw [hrew _ (hEr t), hrew _ hD, hz, add_zero, ← smul_add]
  abel_nf

private theorem polynomial_perturbation_entry {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) (P : ℝ[X]) (i j : n) :
    perturbationDerivative (realDiagonal x) (Matrix.of fun _ _ => (1 : ℂ)) P i j =
      ((dslope P.eval (x i) (x j) : ℝ) : ℂ) := by
  classical
  let H : Matrix n n ℂ := Matrix.of fun _ _ => 1
  change perturbationDerivative (realDiagonal x) H P i j = _
  have he : perturbationDerivative (realDiagonal x) H P i j =
      ((∑ k ∈ P.support, P.coeff k * ∑ l ∈ Finset.range k, x i ^ l * x j ^ (k - 1 - l) : ℝ) : ℂ) := by
    unfold perturbationDerivative realDiagonal
    simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_pow, diagonal_mul, mul_diagonal,
      Pi.pow_apply, Function.comp_apply, H, of_apply, mul_one, Complex.real_smul, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum]
  rw [he]
  congr 1
  by_cases hij : x i = x j
  · rw [hij, dslope_same, Polynomial.deriv, Polynomial.derivative_eval]
    unfold Polynomial.sum
    apply Finset.sum_congr rfl
    intro k _
    rw [show (∑ l ∈ Finset.range k, x j ^ l * x j ^ (k - 1 - l)) = (k : ℝ) * x j ^ (k - 1) by
      calc
        _ = ∑ _l ∈ Finset.range k, x j ^ (k - 1) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [← pow_add, show l + (k - 1 - l) = k - 1 by
            have := Finset.mem_range.mp hl
            omega]
        _ = _ := by simp [nsmul_eq_mul]]
    ring
  · rw [dslope_of_ne _ (Ne.symm hij), slope_def_field]
    apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hij))).2
    rw [Finset.sum_mul, Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, show (x j - x i) = -(x i - x j) by ring, mul_neg, geom_sum₂_mul]
    ring

/-- Monotonicity on positive definite matrices forces positive semidefiniteness
of every Löwner matrix formed at distinct points of differentiability. -/
private theorem loewner_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (x : n → ℝ) (hx : Function.Injective x) (hxpos : ∀ i, 0 < x i)
    (hf : ∀ i, DifferentiableAt ℝ f (x i))
    (hm : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef → A ≤ B → cfc f A ≤ cfc f B) :
    (Matrix.of fun i j => ((dslope f (x i) (x j) : ℝ) : ℂ)).PosSemidef := by
  let D := realDiagonal x
  let H : Matrix n n ℂ := Matrix.of fun _ _ => 1
  have hd : D.PosDef := Matrix.PosDef.diagonal fun i => by
    change (0 : ℂ) < ((x i : ℝ) : ℂ)
    exact_mod_cast hxpos i
  have hp : H.PosSemidef := by
    let W : Matrix Unit n ℂ := Matrix.of fun _ _ => 1
    have hW : Wᴴ * W = H := by
      ext i j
      simp [W, H, Matrix.mul_apply]
    rw [← hW]
    exact Matrix.posSemidef_conjTranspose_mul_self W
  obtain ⟨P, hP, hlim⟩ := cfc_divided_difference_limit x hx hf H hp.isHermitian
  have hn : 0 ≤ perturbationDerivative D H P := by
    apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => (0 : Matrix n n ℂ)) tendsto_const_nhds hlim
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
    have htp := smul_nonneg ht.le hp.nonneg
    have hB := hd.add_posSemidef htp.posSemidef
    exact smul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr
      (hm D (D + t • H) hd hB (le_add_of_nonneg_right htp)))
  have he : perturbationDerivative D H P = Matrix.of (fun i j => ((dslope f (x i) (x j) : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.of_apply, polynomial_perturbation_entry]
    congr 1
    by_cases hij : x j = x i
    · rw [hij, dslope_same, dslope_same, P.deriv, (hP i).2]
    · rw [dslope_of_ne _ hij, dslope_of_ne _ hij, slope_def_field, slope_def_field,
        (hP i).1, (hP j).1]
  exact (he ▸ hn).posSemidef



/-! ## Passage between compact and half-line kernels -/

private def interpolatingKernel (x : ℝ) (s : I) : ℝ := (x - 1) / (1 + (x - 1) * (s : ℝ))

private theorem interpolatingKernel_den_pos {x : ℝ} (hx : 0 < x) (s : I) :
    0 < 1 + (x - 1) * (s : ℝ) := by
  by_cases hx₁ : 1 ≤ x
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (unitInterval.nonneg s)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx₁)) (unitInterval.one_minus_nonneg s)]

private def continuousKernel (x : ℝ) (hx : 0 < x) : C(I, ℝ) where
  toFun := interpolatingKernel x
  continuous_toFun := by
    unfold interpolatingKernel
    exact continuous_const.div₀ (by fun_prop) (fun s => (interpolatingKernel_den_pos hx s).ne')

private theorem compactMeasure_mass_le {ρ : FiniteMeasure I} {x : ℝ} (hx : 1 < x) {d : ℝ}
    (hd : d = ∫ s, (1 + (x - 1) * (s : ℝ))⁻¹ ∂(ρ : Measure I)) :
    (ρ.mass : ℝ) ≤ x * d := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  let b (s : I) := (1 + (x - 1) * (s : ℝ))⁻¹
  have hb : Continuous b := by
    apply Continuous.inv₀ (by fun_prop)
    exact fun s => (interpolatingKernel_den_pos hx₀ s).ne'
  have h := integral_mono (integrable_const (μ := (ρ : Measure I)) x⁻¹)
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace b)) (fun s => by
      exact inv_anti₀ (interpolatingKernel_den_pos hx₀ s) (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (unitInterval.one_minus_nonneg s)]))
  have hmass : (ρ : Measure I).real univ = (ρ.mass : ℝ) := by
    rw [measureReal_def]
    simpa only [ENNReal.coe_toReal] using congrArg ENNReal.toReal ρ.ennreal_mass.symm
  change (∫ _ : I, x⁻¹ ∂(ρ : Measure I)) ≤ (∫ s, (1 + (x - 1) * (s : ℝ))⁻¹ ∂(ρ : Measure I)) at h
  rw [integral_const, hmass, smul_eq_mul, ← div_eq_mul_inv, ← hd] at h
  exact (div_le_iff₀ hx₀).mp h |>.trans_eq (mul_comm _ _)

/-- Multiplication by the coordinate converts the compact representation of the
zero-based quotient to an affine term plus a compact resolvent integral. -/
private theorem compact_slope_of_quotient {f : ℝ → ℝ} (ρ : FiniteMeasure I)
    (h : ∀ x > 0, (f x - f 0) / x = (f 1 - f 0) / 1 +
      ∫ s, interpolatingKernel x s ∂(ρ : Measure I)) :
    ∀ x > 0, f x = f 0 + x * (f 1 - f 0) +
      (x - 1) * ∫ s, x / (1 + (x - 1) * (s : ℝ)) ∂(ρ : Measure I) := by
  intro x hx
  have he (s : I) : x * interpolatingKernel x s =
      (x - 1) * (x / (1 + (x - 1) * (s : ℝ))) := by
    unfold interpolatingKernel
    ring
  -- The quotient representation gives a line through the zero endpoint plus a resolvent term.
  have hraw : f x = f 0 + x * (f 1 - f 0) +
      (x - 1) * ∫ s, x / (1 + (x - 1) * (s : ℝ)) ∂(ρ : Measure I) := by
    have ht := h x hx
    rw [div_one, div_eq_iff hx.ne'] at ht
    have hi : x * (∫ s, interpolatingKernel x s ∂(ρ : Measure I)) =
        (x - 1) * ∫ s, x / (1 + (x - 1) * (s : ℝ)) ∂(ρ : Measure I) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall he)
    nlinarith [ht, hi]
  exact hraw


private def compactSlope (x : ℝ) (s : I) : ℝ := x / (1 + (x - 1) * (s : ℝ))

private theorem compactSlope_den_pos {x : ℝ} (hx : 0 < x) (s : I) :
    0 < 1 + (x - 1) * (s : ℝ) := by
  have h₀ := unitInterval.nonneg s
  have h₁ := unitInterval.le_one s
  by_cases hx₁ : 1 ≤ x
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) h₀]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx₁)) (sub_nonneg.mpr h₁)]

private theorem compactSlope_bounds {x : ℝ} (hx : 0 < x) (s : I) :
    0 ≤ compactSlope x s ∧ compactSlope x s ≤ max x 1 := by
  have hden := compactSlope_den_pos hx s
  refine ⟨div_nonneg hx.le hden.le, ?_⟩
  unfold compactSlope
  apply (div_le_iff₀ hden).2
  by_cases hx₁ : 1 ≤ x
  · rw [max_eq_left hx₁]
    have hp := mul_nonneg (sub_nonneg.mpr hx₁) (unitInterval.nonneg s)
    nlinarith [mul_nonneg hx.le hp]
  · rw [max_eq_right (le_of_not_ge hx₁), one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx₁)) (unitInterval.one_minus_nonneg s)]

private theorem compactSlope_integrable {x : ℝ} (hx : 0 < x) (ρ : Measure I) [IsFiniteMeasure ρ] :
    Integrable (compactSlope x) ρ := by
  apply (integrable_const (max x 1)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold compactSlope
    fun_prop
  · exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (compactSlope_bounds hx s).1]
      exact (compactSlope_bounds hx s).2

private theorem compactSlope_at_zero (ρ : Measure I) [IsFiniteMeasure ρ] :
    Tendsto (fun x => ∫ s, compactSlope x s ∂ρ) (𝓝[>] (0 : ℝ)) (𝓝 (ρ.real {1})) := by
  rw [← integral_indicator_one (μ := ρ) (measurableSet_singleton (1 : I))]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : I => (1 : ℝ))
  · exact Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      unfold compactSlope
      fun_prop
  · have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    filter_upwards [hpos, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with x hx hx₁
    exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (compactSlope_bounds hx s).1]
      simpa [max_eq_right hx₁.le] using (compactSlope_bounds hx s).2
  · exact integrable_const 1
  · apply Eventually.of_forall
    intro s
    by_cases hs : s = 1
    · subst s
      have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
      have h : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
      simp only [indicator_of_mem (mem_singleton (1 : I)), Pi.one_apply]
      refine h.congr' ?_
      filter_upwards [hpos] with x hx
      unfold compactSlope
      change 1 = x / (1 + (x - 1) * 1)
      rw [mul_one, show 1 + (x - 1) = x by ring, div_self hx.ne']
    · simp only [indicator_of_notMem (fun h => hs (mem_singleton_iff.mp h))]
      have hs₁ : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) (unitInterval.coe_ne_one.mpr hs)
      have hc : ContinuousAt (fun x : ℝ => compactSlope x s) 0 := by
        unfold compactSlope
        fun_prop (disch := linarith)
      simpa [compactSlope] using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem compactSlope_one (x : ℝ) (hx : 0 < x) : compactSlope x 1 = 1 := by
  change x / (1 + (x - 1) * 1) = 1
  rw [mul_one, show 1 + (x - 1) = x by ring, div_self hx.ne']

private theorem compactSlope_zero (x : ℝ) : compactSlope x 0 = x := by
  change x / (1 + (x - 1) * 0) = x
  ring

private abbrev InnerInterval := {s : I // s ∈ (Ioo 0 1 : Set I)}

private def rayParameter (s : InnerInterval) : PosReal :=
  ⟨(1 - (s.1 : ℝ)) / (s.1 : ℝ), div_pos (sub_pos.mpr s.2.2) s.2.1⟩

private theorem rayParameter_measurable : Measurable rayParameter := by
  apply Measurable.subtype_mk
  fun_prop

private def density (t : PosReal) : ℝ≥0∞ := ENNReal.ofReal ((1 + t.1) ^ 2)

private theorem density_measurable : Measurable density := by
  unfold density
  fun_prop

private theorem density_weight (t : PosReal) : (density t).toReal * (1 + t.1)⁻¹ ^ 2 = 1 := by
  have ht : 0 < (t : ℝ) := t.2
  have h : 0 < 1 + t.1 := by positivity
  rw [density, ENNReal.toReal_ofReal (sq_nonneg _), inv_pow, mul_inv_cancel₀ (pow_ne_zero _ h.ne')]

private theorem density_kernel_eq {x : ℝ} (hx : 0 < x) (s : InnerInterval) :
    (density (rayParameter s)).toReal * representationKernel x (rayParameter s) =
      (x - 1) * compactSlope x s.1 := by
  have hs : 0 < (s.1 : ℝ) := s.2.1
  have hs₁ : (s.1 : ℝ) < 1 := s.2.2
  have hs' : 0 < (1 - (s.1 : ℝ)) / (s.1 : ℝ) := div_pos (sub_pos.mpr hs₁) hs
  have h₁s : 0 < 1 + (1 - (s.1 : ℝ)) / (s.1 : ℝ) := by positivity
  have hxs : 0 < x + (1 - (s.1 : ℝ)) / (s.1 : ℝ) := by positivity
  have hden := compactSlope_den_pos hx s.1
  unfold density representationKernel compactSlope
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  dsimp only [rayParameter]
  have h₁ : 1 + (1 - (s.1 : ℝ)) / (s.1 : ℝ) = (s.1 : ℝ)⁻¹ := by
    field_simp
    ring
  have h₂ : x + (1 - (s.1 : ℝ)) / (s.1 : ℝ) =
      (1 + (x - 1) * (s.1 : ℝ)) / (s.1 : ℝ) := by
    field_simp
    ring
  rw [h₁, h₂]
  have hnorm : 1 - (s.1 : ℝ) + (s.1 : ℝ) * x ≠ 0 := by
    have : 1 - (s.1 : ℝ) + (s.1 : ℝ) * x = 1 + (x - 1) * (s.1 : ℝ) := by ring
    rw [this]
    exact hden.ne'
  field_simp [hden.ne', hs.ne']
  ring_nf
  field_simp [hnorm]
  ring

/-- A compact resolvent representation of the divided difference implies the
half-line representation by separating the two endpoint atoms and transporting the interior. -/
private theorem halfLineRepresentation_of_compactSlope {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (ρ : Measure I) [IsFiniteMeasure ρ]
    (hρ : ∀ x > 0, f x = f 0 + x * (f 1 - f 0) + (x - 1) * ∫ s, compactSlope x s ∂ρ) :
    ∃ (a b : ℝ) (μ : Measure PosReal), HalfLineRepresentation f a b μ := by
  let ν : Measure InnerInterval := ρ.comap Subtype.val
  let m := ν.map rayParameter
  let μ := m.withDensity density
  let b := ρ.real {0}
  let a := f 1 - f 0 - b
  have : IsFiniteMeasure ν := by
    dsimp only [ν]
    infer_instance
  have : IsFiniteMeasure m := Measure.isFiniteMeasure_map ν rayParameter
  have hfinite : ∀ᵐ t ∂m, density t < ∞ := Eventually.of_forall fun t => ENNReal.ofReal_lt_top
  have h_atom : ρ.real {1} = 0 := by
    have hfleft := (hf 0 (self_mem_Ici : (0 : ℝ) ∈ Ici 0)).mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0)
    have hlin : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (0 : ℝ)) (𝓝 (0 - 1)) :=
      ((continuous_id.sub continuous_const).continuousAt : ContinuousAt (fun x : ℝ => x - 1) 0).mono_left
        nhdsWithin_le_nhds
    have h_aff : ContinuousAt (fun x : ℝ => f 0 + x * (f 1 - f 0)) 0 := by fun_prop
    have hlim : Tendsto (fun x : ℝ => f 0 + x * (f 1 - f 0) +
          (x - 1) * ∫ s, compactSlope x s ∂ρ)
        (𝓝[>] (0 : ℝ)) (𝓝 (f 0 - ρ.real {1})) := by
      simpa [sub_eq_add_neg] using (h_aff.tendsto.mono_left nhdsWithin_le_nhds).add
        (hlin.mul (compactSlope_at_zero ρ))
    have hlim' : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0 - ρ.real {1})) := by
      refine hlim.congr' ?_
      filter_upwards [show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin] with x hx
      exact (hρ x hx).symm
    linarith [tendsto_nhds_unique hfleft hlim']
  have h_split (x : ℝ) (hx : 0 < x) :
      (∫ s, compactSlope x s ∂ρ) = b * x + ρ.real {1} + ∫ s : InnerInterval, compactSlope x s.1 ∂ν := by
    have hint := compactSlope_integrable hx ρ
    have hs : (Ioo (0 : I) 1) = ({0} ∪ {1})ᶜ := by
      ext s
      simp only [mem_Ioo, mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      exact and_congr ((bot_le : (0 : I) ≤ s).lt_iff_ne.trans ne_comm) ((le_top : s ≤ (1 : I)).lt_iff_ne)
    rw [integral_subtype_comap measurableSet_Ioo (compactSlope x), hs]
    rw [← integral_add_compl ((measurableSet_singleton (0 : I)).union (measurableSet_singleton 1)) hint]
    rw [setIntegral_union (by simp) (measurableSet_singleton _) hint.integrableOn hint.integrableOn,
      integral_singleton, integral_singleton, compactSlope_zero, compactSlope_one x hx]
    simp [smul_eq_mul, b]
  refine ⟨a, b, μ, by exact ENNReal.toReal_nonneg, ?_, ?_⟩
  · apply (integrable_withDensity_iff_integrable_smul' density_measurable hfinite).2
    convert (integrable_const (μ := m) (1 : ℝ)) using 1
    funext t
    exact density_weight t
  · intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · have hz : representationKernel 0 = 0 := by funext t; simp [representationKernel]
      simp [hz]
    let F := fun t => (density t).toReal * representationKernel x t
    have hFmeas : Measurable F := by
      unfold F representationKernel
      unfold density
      fun_prop
    have hInt : Integrable F m := by
      apply (integrable_map_measure hFmeas.aestronglyMeasurable rayParameter_measurable.aemeasurable).mpr
      have hcomp : F ∘ rayParameter = fun s : InnerInterval => (x - 1) * compactSlope x s.1 :=
        funext (density_kernel_eq hx)
      rw [hcomp]
      have hbase := (integrableOn_iff_comap_subtypeVal (μ := ρ) measurableSet_Ioo).mp
        ((compactSlope_integrable hx ρ).integrableOn (s := Ioo 0 1))
      exact hbase.const_mul (x - 1)
    constructor
    · exact (integrable_withDensity_iff_integrable_smul' density_measurable hfinite).2 hInt
    rw [show (∫ t, representationKernel x t ∂μ) = ∫ t, F t ∂m from
      integral_withDensity_eq_integral_toReal_smul density_measurable hfinite _,
      show (∫ t, F t ∂m) = ∫ s, F (rayParameter s) ∂ν from
        integral_map rayParameter_measurable.aemeasurable hFmeas.aestronglyMeasurable,
      integral_congr_ae (Eventually.of_forall (density_kernel_eq hx)), integral_const_mul,
      hρ x hx, h_split x hx]
    dsimp only [a]
    rw [h_atom]
    ring


/-! ## Construction of the representing measure -/

private theorem scalar_monotone_of_matrix_monotone {g : ℝ → ℝ} (hg : positiveMatrixMonotone g) :
    MonotoneOn g (Ioi 0) := by
  intro a ha b hb hab
  let A := realDiagonal (fun _ : Unit => a)
  let B := realDiagonal (fun _ : Unit => b)
  have hA : A.PosDef := PosDef.diagonal fun _ => by
    change (0 : ℂ) < (a : ℂ)
    exact_mod_cast (show 0 < a from ha)
  have hB : B.PosDef := PosDef.diagonal fun _ => by
    change (0 : ℂ) < (b : ℂ)
    exact_mod_cast (show 0 < b from hb)
  have hAB : A ≤ B := by
    apply Matrix.le_iff.mpr
    have he : B - A = realDiagonal (fun _ : Unit => b - a) := by simp [A, B, realDiagonal, diagonal_sub]
    rw [he]
    exact PosSemidef.diagonal fun _ => by
      change (0 : ℂ) ≤ (↑(b - a) : ℂ)
      exact_mod_cast sub_nonneg.mpr hab
  have h := hg Unit A B hA hB hAB
  rw [cfc_realDiagonal, cfc_realDiagonal] at h
  have ht := (Matrix.le_iff.mp h).diag_nonneg (i := ())
  have hc : (0 : ℂ) ≤ (↑(g b - g a) : ℂ) := by
    simpa [realDiagonal, Matrix.sub_apply, Function.comp_def, Complex.ofReal_sub] using ht
  exact sub_nonneg.mp (by exact_mod_cast hc)

private theorem dense_differentiability_of_monotoneOn {k : ℝ → ℝ} (hk : MonotoneOn k (Ioi 0)) :
    Ioi (0 : ℝ) ⊆ closure {x | x ∈ Ioi (0 : ℝ) ∧ DifferentiableAt ℝ k x} := by
  let D := {x | x ∈ Ioi (0 : ℝ) ∧ DifferentiableAt ℝ k x}
  have hD : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ D := by
    filter_upwards [hk.ae_differentiableWithinAt measurableSet_Ioi,
      ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x h hx
    exact ⟨hx, h.differentiableAt (isOpen_Ioi.mem_nhds hx)⟩
  intro x hx
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  have hU' : U ∩ Ioi (0 : ℝ) ∈ 𝓝 x := inter_mem hU (isOpen_Ioi.mem_nhds hx)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hU'
  have hpos : 0 < (volume.restrict (Ioi (0 : ℝ))) (Metric.ball x e) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (hball.trans inter_subset_right)]
    exact Metric.measure_ball_pos volume x he
  have he' : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Metric.ball x e → t ∈ D :=
    hD.mono fun _ ht _ => ht
  have hf : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))).restrict (Metric.ball x e), t ∈ D :=
    (ae_restrict_iff' measurableSet_ball).mpr he'
  have : NeBot (ae ((volume.restrict (Ioi (0 : ℝ))).restrict (Metric.ball x e))) := by
    rw [ae_neBot]
    intro h
    exact hpos.ne' (by simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℝ => μ univ) h)
  obtain ⟨t, ht, htD⟩ := (hf.and (ae_restrict_mem measurableSet_ball)).exists
  exact ⟨t, (hball htD).1, ht⟩

private theorem loewner_relation {h : ℝ → ℝ} {a b : ℝ} (ha : DifferentiableAt ℝ h a) :
    dslope (fun x => x * h x) a b = h a - b * dslope (fun x => -h x) a b := by
  by_cases he : b = a
  · subst b
    rw [dslope_same, dslope_same]
    have h₁ := (hasDerivAt_id a).mul ha.hasDerivAt
    change HasDerivAt (fun x => x * h x) (1 * h a + a * deriv h a) a at h₁
    have h₂ : HasDerivAt (fun x => -h x) (-(deriv h a)) a := ha.hasDerivAt.neg
    rw [h₁.deriv, h₂.deriv]
    ring
  · rw [dslope_of_ne _ he, dslope_of_ne _ he, slope_def_field, slope_def_field]
    field_simp [sub_ne_zero.mpr he]
    ring

private def inverseKernel (x : ℝ) (s : I) : ℝ := (1 + (x - 1) * (s : ℝ))⁻¹

private def inverseContinuousKernel (x : ℝ) (hx : 0 < x) : C(I, ℝ) where
  toFun := inverseKernel x
  continuous_toFun := by
    unfold inverseKernel
    exact Continuous.inv₀ (by fun_prop) (fun s => (interpolatingKernel_den_pos hx s).ne')

private theorem continuousOn_integralInverseKernel (ρ : Measure I) [IsFiniteMeasure ρ] :
    ContinuousOn (fun x => ∫ s, inverseKernel x s ∂ρ) (Ioi 0) := by
  intro z hz
  have hz : 0 < z := hz
  let h := min 1 (z / 2)
  have hh : 0 < h := lt_min zero_lt_one (by positivity)
  refine (tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 z) (fun _ : I => h⁻¹) ?_ ?_ (integrable_const _) ?_).mono_left nhdsWithin_le_nhds
  · exact Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      unfold inverseKernel
      fun_prop
  · filter_upwards [lt_mem_nhds (show z / 2 < z by linarith)] with x hx
    apply Eventually.of_forall
    intro s
    have hden : 0 < 1 + (x - 1) * (s : ℝ) := interpolatingKernel_den_pos (by linarith) s
    have hd : h ≤ 1 + (x - 1) * (s : ℝ) := by
      by_cases h₁ : 1 ≤ x
      · exact min_le_left _ _ |>.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (unitInterval.nonneg s)])
      · apply (min_le_right _ _).trans
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h₁)) (unitInterval.one_minus_nonneg s)]
    rw [inverseKernel, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
    exact inv_anti₀ hh hd
  · apply Eventually.of_forall
    intro s
    have hc : ContinuousAt (fun x => inverseKernel x s) z := by
      unfold inverseKernel
      fun_prop (disch := exact (interpolatingKernel_den_pos hz s).ne')
    exact hc.tendsto

private theorem exists_inverseKernel_measure {k : ℝ → ℝ}
    (hk : positiveMatrixMonotone k) {h : ℝ → ℝ}
    (hhc : ContinuousOn h (Ioi 0)) (hh : positiveMatrixMonotone (fun x => -h x))
    (he : ∀ x > 0, k x = x * h x) (hder : ∀ x > 0, DifferentiableAt ℝ k x → DifferentiableAt ℝ h x) :
    ∃ ρ : FiniteMeasure I, ∀ x > 0, h x = ∫ s, inverseKernel x s ∂(ρ : Measure I) := by
  classical
  let D := {x | x ∈ Ioi (0 : ℝ) ∧ DifferentiableAt ℝ k x}
  have hd : Ioi (0 : ℝ) ⊆ closure D := dense_differentiability_of_monotoneOn (scalar_monotone_of_matrix_monotone hk)
  have hd' : D ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.mp (hd (show (2 : ℝ) ∈ Ioi 0 from by norm_num))
    (Ioi (1 : ℝ)) (isOpen_Ioi.mem_nhds (by norm_num : (2 : ℝ) ∈ Ioi 1))
  have hy₀ : 0 < y := hyD.1
  let yD : D := ⟨y, hyD⟩
  let E (x : D) : Set (FiniteMeasure I) := {ρ | h x = ∫ s, inverseKernel x s ∂(ρ : Measure I)}
  let W := Real.toNNReal (y * h y)
  have hclosed (x : D) : IsClosed (E x) :=
    isClosed_eq continuous_const (FiniteMeasure.continuous_integral_continuousMap
      (inverseContinuousKernel x x.property.1))
  have hcompact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace I W
  obtain ⟨ρ, _, hρ⟩ := hcompact.inter_iInter_nonempty E hclosed (fun F => by
    let G := insert yD F
    let x : G → ℝ := fun i => i.1.1
    have xinj : Function.Injective x := fun _ _ hh => Subtype.ext (Subtype.ext hh)
    have x₀ (i : G) : 0 < x i := i.1.2.1
    have : Nonempty G := ⟨⟨yD, Finset.mem_insert_self _ _⟩⟩
    let L : Mat G := Matrix.of fun i j => ((dslope (fun t => -h t) (x i) (x j) : ℝ) : ℂ)
    let M : Mat G := Matrix.of fun i j => ((dslope k (x i) (x j) : ℝ) : ℂ)
    have hd' (i : G) := hder (x i) (x₀ i) i.1.2.2
    have hL : 0 ≤ L := (loewner_posSemidef x xinj x₀ (fun i => (hd' i).neg) (hh G)).nonneg
    have hM : 0 ≤ M := (loewner_posSemidef x xinj x₀ (fun i => i.1.2.2) (hk G)).nonneg
    have hrel (i j : G) : M i j = (h (x i) : ℂ) - (x j : ℂ) * L i j := by
      change ((dslope k (x i) (x j) : ℝ) : ℂ) = (h (x i) : ℂ) - (x j : ℂ) *
        ((dslope (fun t => -h t) (x i) (x j) : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      have hds : dslope k (x i) (x j) = dslope (fun t => t * h t) (x i) (x j) := by
        by_cases hij : x j = x i
        · rw [hij, dslope_same, dslope_same]
          exact Filter.EventuallyEq.deriv_eq (by
            filter_upwards [lt_mem_nhds (x₀ i)] with t ht
            exact he t ht)
        · simp [dslope_of_ne _ hij, slope_def_field, he _ (x₀ i), he _ (x₀ j)]
      exact hds.trans (loewner_relation (hd' i))
    obtain ⟨ρ, hr⟩ := finite_interpolation_of_psd_pencil x (fun i => h (x i)) x₀ L M hL hM hrel
    have hry : h y = ∫ s, inverseKernel y s ∂(ρ : Measure I) := hr ⟨yD, Finset.mem_insert_self _ _⟩
    have hw := compactMeasure_mass_le hy hry
    refine ⟨ρ, ?_, mem_iInter₂.mpr ?_⟩
    · change ρ.mass ≤ W
      exact_mod_cast hw.trans (le_max_left (y * h y) 0)
    · intro i hi
      exact hr ⟨i, Finset.mem_insert_of_mem hi⟩)
  have hh₂ := continuousOn_integralInverseKernel (ρ : Measure I)
  have heq : EqOn h (fun x => ∫ s, inverseKernel x s ∂(ρ : Measure I)) D :=
    fun x hx => mem_iInter.mp hρ ⟨x, hx⟩
  exact ⟨ρ, fun x hx => (heq.of_subset_closure hhc hh₂ hd' hd) hx⟩


private theorem exists_translated_compact_representation {g : ℝ → ℝ} (hm : positiveMatrixMonotone g)
    (hc : ContinuousOn g (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    ∃ νs : FiniteMeasure I, ∀ x > 0,
      g (z + x) = g (z + 1) + ∫ s, interpolatingKernel x s ∂(νs : Measure I) := by
  let k := fun x : ℝ => g (z + x) - g z
  let h := fun x : ℝ => k x / x
  have hk : positiveMatrixMonotone k := fun n _ _ _ A B hA hB hAB =>
    monotone_shifted_at_zero hm z hz n A B hA.posSemidef hB.posSemidef hAB
  have hc' : ContinuousOn k (Ioi 0) :=
    (hc.comp (by fun_prop) (fun x hx => add_pos hz hx)).sub continuousOn_const
  have he (x : ℝ) (hx : 0 < x) : k x = x * h x := by
    unfold h
    field_simp
  have hanti : positiveMatrixMonotone (fun x => -h x) := by
    simpa only [h, k, neg_div] using shifted_negative_quotient_monotone hm hc hz
  have hhc : ContinuousOn h (Ioi 0) := hc'.div continuousOn_id (fun _ hx => ne_of_gt hx)
  obtain ⟨ρ, hρ⟩ := exists_inverseKernel_measure hk hhc hanti he
    (fun x hx hd => hd.div differentiableAt_id hx.ne')
  let w (s : I) := ENNReal.ofReal (1 - (s : ℝ))
  have hw : Measurable w := by unfold w; fun_prop
  have hw₁ (s : I) : w s ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [unitInterval.nonneg s])
  let ν := (ρ : Measure I).withDensity w
  have hν : ν ≤ (ρ : Measure I) := by
    have hh := withDensity_mono (μ := (ρ : Measure I)) (Eventually.of_forall hw₁)
    simpa using hh
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (ρ : Measure I) hν
  refine ⟨⟨ν, inferInstance⟩, fun x hx => ?_⟩
  have hi (y : ℝ) (hy : 0 < y) : Integrable (inverseKernel y) (ρ : Measure I) :=
    (inverseContinuousKernel y hy).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrewrite (s : I) : (w s).toReal • interpolatingKernel x s = x * inverseKernel x s - inverseKernel 1 s := by
    dsimp only [w]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (unitInterval.one_minus_nonneg s)]
    unfold inverseKernel interpolatingKernel
    simp only [sub_self, zero_mul, add_zero, inv_one]
    let d := 1 + (x - 1) * (s : ℝ)
    have hd : d ≠ 0 := (interpolatingKernel_den_pos hx s).ne'
    change (1 - (s : ℝ)) * ((x - 1) / d) = x * d⁻¹ - 1
    apply mul_right_cancel₀ hd
    calc
      (1 - (s : ℝ)) * ((x - 1) / d) * d = (1 - (s : ℝ)) * (x - 1) := by
        rw [mul_assoc (1 - (s : ℝ)), div_mul_cancel₀ _ hd]
      _ = x - d := by dsimp only [d]; ring
      _ = (x * d⁻¹ - 1) * d := by
        rw [sub_mul (x * d⁻¹) 1 d, mul_assoc x, inv_mul_cancel₀ hd, mul_one, one_mul]
  have hwfin : ∀ᵐ s ∂(ρ : Measure I), w s < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hcalc : (∫ s, interpolatingKernel x s ∂ν) = x * h x - h 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul hw hwfin,
      integral_congr_ae (Eventually.of_forall hrewrite), integral_sub ((hi x hx).const_mul x) (hi 1 zero_lt_one),
      integral_const_mul, ← hρ x hx, ← hρ 1 zero_lt_one]
  have h₁ := he 1 zero_lt_one
  dsimp only [k] at h₁
  have h₂ := he x hx
  dsimp only [k] at h₂
  change g (z + x) = g (z + 1) + ∫ s, interpolatingKernel x s ∂ν
  linarith

/-- A continuous positive-half-line matrix-monotone function is a mixture of
normalized resolvent kernels, up to the additive value at one. -/
private theorem compact_representation_of_matrix_monotone {g : ℝ → ℝ} (hm : positiveMatrixMonotone g)
    (hc : ContinuousOn g (Ioi 0)) :
    ∃ νs : FiniteMeasure I, ∀ x > 0, g x = g 1 + ∫ s, interpolatingKernel x s ∂(νs : Measure I) := by
  let z (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hz (n : ℕ) : 0 < z n := by unfold z; positivity
  have hz₁ (n : ℕ) : z n ≤ 1 := by
    unfold z
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hzlim : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose νs hνs using fun n => exists_translated_compact_representation hm hc (hz n)
  let B := Real.toNNReal (2 * (g 3 - g 1))
  have hB (n : ℕ) : (νs n).mass ≤ B := by
    have hval := hνs n 2 (by norm_num)
    have hv : g (z n + 2) - g (z n + 1) = ∫ s, inverseKernel 2 s ∂(νs n : Measure I) := by
      rw [hval, add_sub_cancel_left]
      congr 1 with s
      norm_num [interpolatingKernel, inverseKernel, one_div]
    have hm₀ := compactMeasure_mass_le (x := 2) (by norm_num) hv
    have hmono := scalar_monotone_of_matrix_monotone hm
    have ha₀ : 0 < z n + 2 := by linarith [hz n]
    have hb₀ : 0 < z n + 1 := by linarith [hz n]
    have ha : g (z n + 2) ≤ g 3 := hmono ha₀ (by norm_num) (by linarith [hz₁ n])
    have hb : g 1 ≤ g (z n + 1) := hmono (by norm_num) hb₀ (by linarith [hz n])
    have ht : ((νs n).mass : ℝ) ≤ max (2 * (g 3 - g 1)) 0 := by
      exact (show ((νs n).mass : ℝ) ≤ 2 * (g 3 - g 1) by linarith).trans (le_max_left _ _)
    exact_mod_cast ht
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hlu : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hle : (↑(U.map νs) : Filter (FiniteMeasure I)) ≤ 𝓟 {ρ | ρ.mass ≤ B} := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall hB
  obtain ⟨μ, _, hμ⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace I B).ultrafilter_le_nhds _ hle
  have hνslim : Tendsto νs (↑U : Filter ℕ) (𝓝 μ) := by simpa only [Tendsto, Ultrafilter.coe_map] using hμ
  have hlim (x : ℝ) (hx : 0 < x) : Tendsto (fun n => g (z n + x)) (↑U : Filter ℕ) (𝓝 (g x)) := by
    apply (hc.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.comp
    simpa only [zero_add] using (hzlim.mono_left hlu).add_const x
  refine ⟨μ, fun x hx => ?_⟩
  apply tendsto_nhds_unique (hlim x hx)
  have hi : Tendsto (fun n => ∫ s, interpolatingKernel x s ∂(νs n : Measure I)) (↑U : Filter ℕ)
      (𝓝 (∫ s, interpolatingKernel x s ∂(μ : Measure I))) :=
    (FiniteMeasure.continuous_integral_continuousMap (continuousKernel x hx)).continuousAt.tendsto.comp hνslim
  exact ((hlim 1 zero_lt_one).add hi).congr' (Eventually.of_forall fun n => (hνs n x hx).symm)

private theorem exists_halfLineRepresentation_of_operator_convex {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (ho : SemidefiniteOperatorConvex f) :
    ∃ (a b : ℝ) (μ : Measure PosReal), HalfLineRepresentation f a b μ := by
  let g := fun x : ℝ => (f x - f 0) / x
  have hm : positiveMatrixMonotone g := fun n _ _ _ _ _ hA hB hAB =>
    monotone_cfc_divided_difference_zero hf ho hA hB hAB
  have hg : ContinuousOn g (Ioi 0) :=
    ((hf.mono Ioi_subset_Ici_self).sub continuousOn_const).div continuousOn_id fun _ hx => ne_of_gt hx
  obtain ⟨ρ, hρ⟩ := compact_representation_of_matrix_monotone hm hg
  exact halfLineRepresentation_of_compactSlope hf ρ (compact_slope_of_quotient ρ hρ)


/-! ## Coefficient limits and normalization at one -/

private def scaledKernel (x : ℝ) (t : PosReal) : ℝ :=
  ((x - 1) / x) / (1 + t.1) / (x + t.1)

private theorem scaledKernel_eq (x : ℝ) (hx : 0 < x) (t : PosReal) :
    scaledKernel x t = representationKernel x t / x ^ 2 := by
  have ht : 0 < (t : ℝ) := t.2
  unfold scaledKernel representationKernel
  field_simp
  ring

private theorem scaledKernel_integral_tendsto {μ : Measure PosReal}
    (hw : Integrable (fun t : PosReal => (1 + t.1)⁻¹ ^ 2) μ) :
    Tendsto (fun x => ∫ t, scaledKernel x t ∂μ) atTop (𝓝 0) := by
  suffices h : Tendsto (fun x => ∫ t, scaledKernel x t ∂μ) atTop
      (𝓝 (∫ _t : PosReal, (0 : ℝ) ∂μ)) by simpa using h
  apply tendsto_integral_filter_of_dominated_convergence (fun t : PosReal => (1 + t.1)⁻¹ ^ 2)
  · apply Eventually.of_forall
    intro x
    unfold scaledKernel
    exact (by fun_prop : Measurable (fun t : PosReal => (x - 1) / x / (1 + t.1) / (x + t.1))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    apply Eventually.of_forall
    intro t
    have ht : 0 < (t : ℝ) := t.2
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have h1t : 0 < 1 + t.1 := by positivity
    have hxt : 0 < x + t.1 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ scaledKernel x t from by
      unfold scaledKernel
      exact div_nonneg (div_nonneg (div_nonneg (sub_nonneg.mpr hx) hx₀.le) h1t.le) hxt.le)]
    have hfrac : (x - 1) / x ≤ 1 := (div_le_one hx₀).mpr (by linarith)
    unfold scaledKernel
    calc
      _ ≤ 1 / (1 + t.1) / (x + t.1) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hfrac h1t.le) hxt.le
      _ ≤ 1 / (1 + t.1) / (1 + t.1) :=
        div_le_div_of_nonneg_left (by positivity) h1t (add_le_add_left hx _)
      _ = _ := by rw [div_div, ← pow_two, inv_pow, one_div]
  · exact hw
  · apply Eventually.of_forall
    intro t
    have hxlimit : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hratio : Tendsto (fun x : ℝ => (x - 1) / x) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hxlimit
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp
    have hconst : Tendsto (fun _ : ℝ => (1 + t.1)⁻¹) atTop (𝓝 ((1 + t.1)⁻¹)) :=
      tendsto_const_nhds
    have hshift : Tendsto (fun x : ℝ => (x + t.1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop t.1 tendsto_id)
    simpa [scaledKernel, div_eq_mul_inv, mul_assoc] using (hratio.mul hconst).mul hshift

/-- The two coefficient formulas follow from any half-line representation. -/
private theorem halfLineRepresentation_coefficients {f : ℝ → ℝ} {a b : ℝ} {μ : Measure PosReal}
    (h : HalfLineRepresentation f a b μ) :
    Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 b) ∧ a = f 1 - f 0 - b := by
  constructor
  · have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h₀ : Tendsto (fun x : ℝ => f 0 * x⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f 0)).mul (hinv.pow 2)
    have ha : Tendsto (fun x : ℝ => a * x⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a)).mul hinv
    have hp : Tendsto (fun x : ℝ => f 0 * x⁻¹ ^ 2 + a * x⁻¹ + b) atTop (𝓝 b) := by
      simpa using (h₀.add ha).add (tendsto_const_nhds (x := b))
    have hlim := hp.add (scaledKernel_integral_tendsto h.2.1)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hscale : (∫ t, scaledKernel x t ∂μ) = (∫ t, representationKernel x t ∂μ) / x ^ 2 := calc
      _ = ∫ t, representationKernel x t / x ^ 2 ∂μ := integral_congr_ae <|
        Eventually.of_forall (scaledKernel_eq x hx)
      _ = _ := by simp only [div_eq_mul_inv, integral_mul_const]
    change _ = f x / x ^ 2
    rw [hscale, (h.2.2 x hx.le).2]
    field_simp
  · have h1 : f 1 = f 0 + a + b := by
      simpa [representationKernel] using (h.2.2 1 zero_le_one).2
    linarith


private def weight (t : PosReal) : ℝ := 1 / (1 + t.1) ^ 2

private def slopeKernel (x : ℝ) (t : PosReal) : ℝ := x / (x + t.1) / (1 + t.1)

private theorem kernel_factor (x : ℝ) (hx : 0 ≤ x) (t : PosReal) :
    representationKernel x t = (x - 1) * slopeKernel x t := by
  have ht : 0 < (t : ℝ) := t.2
  unfold representationKernel slopeKernel
  field_simp
  ring

private theorem integral_slope_limit (μ : Measure PosReal) (hw : Integrable weight μ) :
    Tendsto (fun x => ∫ t, slopeKernel x t ∂μ) (𝓝 (1 : ℝ)) (𝓝 (∫ t, weight t ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * weight t)
  · apply Eventually.of_forall
    intro x
    apply Measurable.aestronglyMeasurable
    unfold slopeKernel
    fun_prop
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with x hx hx₂
    apply Eventually.of_forall
    intro t
    have ht : 0 < (t : ℝ) := t.2
    have hxt : 0 < x + t.1 := add_pos hx ht
    have h1t : 0 < 1 + t.1 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ slopeKernel x t from by
      unfold slopeKernel
      positivity)]
    unfold slopeKernel weight
    have hbound : x / (x + t.1) ≤ 2 / (1 + t.1) := by
      apply (div_le_div_iff₀ hxt h1t).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hx₂.le) ht.le]
    calc
      _ ≤ (2 / (1 + t.1)) / (1 + t.1) := div_le_div_of_nonneg_right hbound h1t.le
      _ = _ := by rw [div_div, ← pow_two, mul_one_div]
  · exact hw.const_mul 2
  · apply Eventually.of_forall
    intro t
    have ht : 0 < (t : ℝ) := t.2
    have hc : ContinuousAt (fun x => slopeKernel x t) 1 := by
      unfold slopeKernel
      fun_prop (disch := positivity)
    have h_at_one : slopeKernel 1 t = weight t := by
      simp only [slopeKernel, weight, pow_two, div_div]
    rw [← h_at_one]
    exact hc.tendsto

private theorem derivative_of_representation {f : ℝ → ℝ} {a b : ℝ} {μ : Measure PosReal}
    (h : HalfLineRepresentation f a b μ) : HasDerivAt f (a + 2 * b + ∫ t, weight t ∂μ) 1 := by
  have hw : Integrable weight μ := by
    unfold weight
    simpa only [one_div, inv_pow] using h.2.1
  have h1 : f 1 = f 0 + a + b := by
    simpa [representationKernel] using (h.2.2 1 zero_le_one).2
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun x => a + b * (x + 1) + ∫ t, slopeKernel x t ∂μ) (𝓝 (1 : ℝ))
      (𝓝 (a + 2 * b + ∫ t, weight t ∂μ)) := by
    have hpol : ContinuousAt (fun x : ℝ => a + b * (x + 1)) 1 := by fun_prop
    convert hpol.tendsto.add (integral_slope_limit μ hw) using 2
    ring
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hne : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ≠ 1 :=
    (self_mem_nhdsWithin : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ 𝓝[≠] (1 : ℝ))
  filter_upwards [hne, nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x hx hxpos
  have hscale : (∫ t, representationKernel x t ∂μ) =
      (x - 1) * (∫ t, slopeKernel x t ∂μ) := calc
    _ = ∫ t, (x - 1) * slopeKernel x t ∂μ := integral_congr_ae <|
      Eventually.of_forall (kernel_factor x hxpos.le)
    _ = _ := integral_const_mul _ _
  rw [slope_def_field, (h.2.2 x hxpos.le).2, h1, hscale]
  have hx₀ : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

-- The representation theorem provides the measure and the limits used in this step.
private theorem normalization_of_halfLineRepresentation {f : ℝ → ℝ} {a b : ℝ} {μ : Measure PosReal}
    (h : HalfLineRepresentation f a b μ)
    (hb : Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 b))
    (ha : a = f 1 - f 0 - b)
    (hn : ¬ ∃ P : Polynomial ℝ, ∀ x ≥ 0, f x = P.eval x) :
    DifferentiableAt ℝ f 1 ∧ ∃ (b : ℝ) (μ : Measure PosReal),
      0 ≤ b ∧ Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 b) ∧
      0 < deriv f 1 - f 1 + f 0 - b ∧
      let q : PosReal → ℝ := fun t => 1 / (1 + t.1) +
        (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * (1 / (1 + t.1) ^ 2)
      (∀ x ≥ 0, Integrable (fun t => q t * x - x / (x + t.1)) μ ∧
        f x = f 0 + b * x ^ 2 + ∫ t, (q t * x - x / (x + t.1)) ∂μ) ∧
      (b = 0 → 0 ≤ deriv f 1 → ∀ t, 0 ≤ q t) := by
  have hw : Integrable weight μ := by
    unfold weight
    simpa only [one_div, inv_pow] using h.2.1
  have hμ : μ ≠ 0 := by
    intro hzero
    apply hn
    refine ⟨Polynomial.C (f 0) + Polynomial.C a * Polynomial.X +
      Polynomial.C b * Polynomial.X ^ 2, fun x hx => ?_⟩
    simpa [hzero] using (h.2.2 x hx).2
  let m := ∫ t, weight t ∂μ
  have hm : 0 < m := by
    have hpos (t : PosReal) : 0 < weight t := by
      have ht : 0 < (t : ℝ) := t.2
      unfold weight
      positivity
    have hsupp : Function.support weight = univ := by
      ext t
      simp [Function.mem_support, (hpos t).ne']
    change 0 < ∫ t, weight t ∂μ
    rw [integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) hw, hsupp, pos_iff_ne_zero]
    exact fun hz => hμ (Measure.measure_univ_eq_zero.mp hz)
  have hd := derivative_of_representation h
  have hd' : deriv f 1 = a + 2 * b + m := hd.deriv
  have hden : deriv f 1 - f 1 + f 0 - b = m := by linarith
  refine ⟨hd.differentiableAt, b, μ, h.1, hb, hden.symm ▸ hm, ?_, ?_⟩
  · intro x hx
    have hrew (t : PosReal) :
        (1 / (1 + t.1) + (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * weight t) * x -
          x / (x + t.1) = representationKernel x t + (a / m * x) * weight t := by
      rw [hden, ← ha]
      unfold representationKernel
      ring
    change Integrable _ μ ∧ f x = f 0 + b * x ^ 2 + ∫ t, _ ∂μ
    rw [show (fun t : PosReal => (1 / (1 + t.1) +
      (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * (1 / (1 + t.1) ^ 2)) * x -
      x / (x + t.1)) = _ from funext hrew]
    refine ⟨(h.2.2 x hx).1.add (hw.const_mul _), ?_⟩
    rw [integral_add (h.2.2 x hx).1 (hw.const_mul _), integral_const_mul]
    have hcancel : a / m * x * m = a * x := by field_simp
    rw [← show m = (∫ t, weight t ∂μ) from rfl, hcancel, (h.2.2 x hx).2]
    ring
  · intro hzero hder t
    dsimp only
    rw [hden, ← ha]
    have ht : 0 < (t : ℝ) := t.2
    have hbase : 0 < 1 + t.1 := by positivity
    have ham : 0 ≤ m + a := by linarith
    have hnum : 0 ≤ (1 + t.1) + a / m := by
      have hsmall : 0 ≤ 1 + a / m := by
        rw [← div_self hm.ne', ← add_div]
        exact div_nonneg ham hm.le
      linarith
    rw [show 1 / (1 + t.1) + a / m * (1 / (1 + t.1) ^ 2) =
        ((1 + t.1) + a / m) / (1 + t.1) ^ 2 by field_simp]
    positivity

theorem solution (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (ho : SemidefiniteOperatorConvex f)
    (hn : ¬ ∃ P : Polynomial ℝ, ∀ x ≥ 0, f x = P.eval x) :
    DifferentiableAt ℝ f 1 ∧ ∃ (b : ℝ) (mu : Measure PosReal),
      0 ≤ b ∧ Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 b) ∧
      0 < deriv f 1 - f 1 + f 0 - b ∧
      let q : PosReal → ℝ := fun t => 1 / (1 + t.1) +
        (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * (1 / (1 + t.1) ^ 2)
      (∀ x ≥ 0, Integrable (fun t => q t * x - x / (x + t.1)) mu ∧
        f x = f 0 + b * x ^ 2 + ∫ t, (q t * x - x / (x + t.1)) ∂mu) ∧
      (b = 0 → 0 ≤ deriv f 1 → ∀ t, 0 ≤ q t) := by
  obtain ⟨a, b, μ, h⟩ := exists_halfLineRepresentation_of_operator_convex hf ho
  obtain ⟨hb, ha⟩ := halfLineRepresentation_coefficients h
  exact normalization_of_halfLineRepresentation h hb ha hn

end
