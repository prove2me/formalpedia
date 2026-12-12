-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P31.corollary2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:09:32.035505+00:00
-- url     : https://prove2.me/submissions/c3a2f5b0-5d23-42ac-803c-7adf0456c8df

import Definitions.hex_ea.hex_a8.Def_QAlgorithms_Papers_Independent_Bridge50_P31

noncomputable section

open Matrix Filter Set Polynomial
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Topology
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Dependency50.P21 (channelAdjoint)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Support50.P12
  (Alg AlgebraExtension AlgebraDensity PositiveOnConcreteAlgebra supp)
open QAlgorithms.Papers.Independent.Bridge50.P31
  (Conditions FamilyReversible SchwarzOn stateDual supportCorner)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

omit [DecidableEq I] in
private lemma trace_conjTranspose_mul_entries (X Y : Matrix I I ℂ) :
    (Xᴴ * Y).trace = ∑ p : I × I, conj (X p.1 p.2) * Y p.1 p.2 := by
  rw [Fintype.sum_prod_type' (fun i j => conj (X i j) * Y i j)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    starRingEnd_apply]
  exact Finset.sum_comm

omit [DecidableEq J] in
private lemma trace_channelAdjoint (T : MatrixMap I J) (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    ((T X)ᴴ * Y).trace = (Xᴴ * channelAdjoint T Y).trace := by
  have hX : (∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ)) = X := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single X).symm
  have hTX (k l : J) : T X k l =
      ∑ p : I × I, X p.1 p.2 * T (Matrix.single p.1 p.2 1) k l := by
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Fintype.sum_prod_type' (fun i j => X i j * T (Matrix.single i j 1) k l)).symm
  have hAdjoint (i j : I) : channelAdjoint T Y i j =
      ∑ q : J × J, conj (T (Matrix.single i j 1) q.1 q.2) * Y q.1 q.2 := by
    exact (Fintype.sum_prod_type' (fun k l => conj (T (Matrix.single i j 1) k l) * Y k l)).symm
  simp_rw [trace_conjTranspose_mul_entries, hTX, hAdjoint, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma trace_mul_nonneg_of_posSemidef {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [Matrix.star_eq_conjTranspose, mul_assoc, Matrix.trace_mul_comm Cᴴ (C * Y)]
  exact (hY.mul_mul_conjTranspose_same C).trace_nonneg

-- Positive and negative parts of elements of a concrete star subalgebra stay in it.
private lemma map_eq_zero_of_posSemidef {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Alg I) (F : Mat I →ₗ[ℂ] V)
    (hF : ∀ X ∈ A, X.PosSemidef → F X = 0) {X : Mat I} (hX : X ∈ A) : F X = 0 := by
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  have h_self (Y : Mat I) (hYA : Y ∈ A) (hY : IsSelfAdjoint Y) : F Y = 0 := by
    have hplus : Y⁺ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁺ : ℝ → ℝ) hYA
    have hminus : Y⁻ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hYA
    rw [← CFC.posPart_sub_negPart Y hY, map_sub,
      hF _ hplus (CFC.posPart_nonneg Y).posSemidef,
      hF _ hminus (CFC.negPart_nonneg Y).posSemidef, sub_zero]
  have hreal : (realPart X : Mat I) ∈ A := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.add_mem hX (A.star_mem' hX)) _
  have himag : (imaginaryPart X : Mat I) ∈ A := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.smul_mem (A.sub_mem hX (A.star_mem' hX)) _) _
  rw [← realPart_add_I_smul_imaginaryPart X, map_add, map_smul,
    h_self _ hreal (realPart X).property, h_self _ himag (imaginaryPart X).property,
    smul_zero, add_zero]

private lemma posSemidef_of_trace_test (A : Alg I) {Y : Mat I} (hY : Y ∈ A)
    (htrace : ∀ X ∈ A, X.PosSemidef → 0 ≤ (X * Y).trace) : Y.PosSemidef := by
  let D := Y - Yᴴ
  let F : Mat I →ₗ[ℂ] ℂ := (Matrix.traceLinearMap I ℂ ℂ).comp (LinearMap.mulRight ℂ D)
  have hF : ∀ X ∈ A, X.PosSemidef → F X = 0 := by
    intro X hXA hX
    change (X * (Y - Yᴴ)).trace = 0
    have hconj : (X * Yᴴ).trace = conj (X * Y).trace := by
      change _ = star (X * Y).trace
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        hX.isHermitian.eq, Matrix.trace_mul_comm]
    rw [mul_sub, trace_sub, hconj, Complex.conj_eq_iff_im.mpr
      (Complex.nonneg_iff.mp (htrace X hXA hX)).2.symm, sub_self]
  have hD : D ∈ A := A.sub_mem hY (A.star_mem' hY)
  have hzero : (Dᴴ * D).trace = 0 := map_eq_zero_of_posSemidef A F hF (A.star_mem' hD)
  have hHerm : Y.IsHermitian := (sub_eq_zero.mp
      (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero)).symm
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  have hneg : Y⁻ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hY
  have hps : Y⁻.PosSemidef := (CFC.negPart_nonneg Y).posSemidef
  have hprod : Y⁻ * Y = -(Y⁻ * Y⁻) := calc
    Y⁻ * Y = Y⁻ * (Y⁺ - Y⁻) := congrArg (Y⁻ * ·) (CFC.posPart_sub_negPart Y hHerm.isSelfAdjoint).symm
    _ = _ := by rw [mul_sub, CFC.negPart_mul_posPart, zero_sub]
  have h := htrace _ hneg hps
  rw [hprod, trace_neg, neg_nonneg] at h
  have hnegZero : Y⁻ = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hps.isHermitian.eq]
    exact le_antisymm h (trace_mul_nonneg_of_posSemidef hps hps)
  have hp := CFC.posPart_nonneg Y
  rw [← CFC.posPart_sub_negPart Y hHerm.isSelfAdjoint, hnegZero, sub_zero]
  exact hp.posSemidef

private lemma channelAdjoint_posSemidef (A : Alg I) (T : MatrixMap I J)
    (hmap : ∀ Y, channelAdjoint T Y ∈ A) (hpos : PositiveOnConcreteAlgebra A T)
    {Y : Mat J} (hY : Y.PosSemidef) : (channelAdjoint T Y).PosSemidef := by
  apply posSemidef_of_trace_test A (hmap Y)
  intro X hXA hX
  have hTX := hpos X hXA hX
  rw [← hX.isHermitian.eq, ← trace_channelAdjoint T, hTX.isHermitian.eq]
  exact trace_mul_nonneg_of_posSemidef hTX hY

private lemma supportPower_mul (M : Mat I) (hM : M.PosSemidef) (s t : ℝ) :
    supportPower M s * supportPower M t = supportPower M (s + t) := by
  unfold supportPower
  rw [← cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
    (M.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = 0
  · simp [h]
  · have hx' : 0 ≤ x := spectrum_nonneg_of_nonneg hM.nonneg hx
    simp [h, Real.rpow_add (lt_of_le_of_ne hx' (Ne.symm h))]

private lemma supportPower_one (M : Mat I) (hM : M.IsHermitian) :
    supportPower M 1 = M := by
  refine (cfc_congr (g := fun x : ℝ => x) ?_).trans (cfc_id' ℝ M hM.isSelfAdjoint)
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

private lemma supportPower_zero_of_posDef (M : Mat I) (hM : M.PosDef) :
    supportPower M 0 = 1 := by
  have hzero : (0 : ℝ) ∉ spectrum ℝ M :=
    spectrum.zero_notMem ℝ (hM.posSemidef.posDef_iff_isUnit.mp hM)
  refine (cfc_congr (g := fun _ : ℝ => 1) ?_).trans (cfc_const_one ℝ M (ha := hM.isHermitian.isSelfAdjoint))
  intro x hx
  have hx' : x ≠ 0 := fun h => hzero (h ▸ hx)
  simp [hx']

private lemma supportPower_hermitian (M : Mat I) (s : ℝ) :
    (supportPower M s)ᴴ = supportPower M s :=
  IsSelfAdjoint.cfc

private lemma supportPower_mem (A : Alg I) {M : Mat I} (hM : M ∈ A) (s : ℝ) :
    supportPower M s ∈ A := by
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  exact cfc_mem (𝕜' := ℂ) _ hM

private def adj (T : MatrixMap I J) : MatrixMap J I where
  toFun := channelAdjoint T
  map_add' X Y := by
    ext i j
    simp [channelAdjoint, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [channelAdjoint, Matrix.smul_apply, ← Finset.mul_sum, mul_left_comm]

private lemma trace_pair (T : MatrixMap I J) (x : Mat I) (y : Mat J) :
    ((T x)ᴴ * y).trace = (xᴴ * adj T y).trace :=
  trace_channelAdjoint T x y

private lemma trace_separates (A : Alg I) {x y : Mat I} (hx : x ∈ A) (hy : y ∈ A)
    (h : ∀ z ∈ A, (z * x).trace = (z * y).trace) : x = y := by
  have hz := h ((x - y)ᴴ) (A.star_mem' (A.sub_mem hx hy))
  have hz' : ((x - y)ᴴ * (x - y)).trace = 0 := by
    rw [mul_sub, trace_sub, hz, sub_self]
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp hz')

private lemma trace_separates_all {x y : Mat I}
    (h : ∀ z : Mat I, (z * x).trace = (z * y).trace) : x = y :=
  trace_separates ⊤ (by simp) (by simp) (fun z _ => h z)

private lemma adj_adj (T : MatrixMap I J) : adj (adj T) = T := by
  ext x : 1
  apply trace_separates_all
  intro y
  have h := congrArg star (trace_pair T x yᴴ)
  simp only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at h
  simpa only [conjTranspose_conjTranspose] using (trace_pair (adj T) yᴴ x).symm.trans h.symm
private lemma trace_pair_plain (T : MatrixMap I J) (x : Mat I) (y : Mat J)
    (hy : adj T yᴴ = (adj T y)ᴴ) : (y * T x).trace = (adj T y * x).trace := by
  have h := congrArg star (trace_pair T x yᴴ)
  simpa only [← trace_conjTranspose, conjTranspose_mul, hy, conjTranspose_conjTranspose] using h

private lemma supportPower_half_sq (x : Mat I) (hx : x.PosSemidef) :
    supportPower x (1 / 2) * supportPower x (1 / 2) = x := by
  convert supportPower_mul x hx (1 / 2) (1 / 2) using 1
  norm_num [supportPower_one x hx.isHermitian]

private lemma supportPower_neg_mul_half (x : Mat I) (hx : x.PosSemidef) :
    supportPower x (-(1 / 2)) * supportPower x (1 / 2) = supp x := by
  simpa only [neg_add_cancel, supp] using supportPower_mul x hx (-(1 / 2)) (1 / 2)

private lemma supportPower_half_mul_neg (x : Mat I) (hx : x.PosSemidef) :
    supportPower x (1 / 2) * supportPower x (-(1 / 2)) = supp x := by
  simpa only [add_neg_cancel, supp] using supportPower_mul x hx (1 / 2) (-(1 / 2))

private lemma supportPower_inv_mul (x : Mat I) (hx : x.PosDef) :
    supportPower x (-1) * x = 1 := by
  simpa only [neg_add_cancel, supportPower_one x hx.isHermitian,
    supportPower_zero_of_posDef x hx] using supportPower_mul x hx.posSemidef (-1) 1

private lemma supp_idempotent (x : Mat I) (hx : x.PosSemidef) : supp x * supp x = supp x := by
  simpa only [supp, add_zero] using supportPower_mul x hx 0 0

private lemma supp_mul_power (x : Mat I) (hx : x.PosSemidef) (a : ℝ) :
    supp x * supportPower x a = supportPower x a := by
  simpa only [supp, zero_add] using supportPower_mul x hx 0 a

private lemma power_mul_supp (x : Mat I) (hx : x.PosSemidef) (a : ℝ) :
    supportPower x a * supp x = supportPower x a := by
  simpa only [supp, add_zero] using supportPower_mul x hx a 0

private lemma schwarz_positive (A : Alg I) (U : MatrixMap I J) (hU : SchwarzOn A U) :
    PositiveOnConcreteAlgebra A U := by
  intro x hx hp
  let s := supportPower x (1 / 2)
  have hs : sᴴ = s := supportPower_hermitian _ _
  have hsq : s * s = x := supportPower_half_sq x hp
  have h := hU s (supportPower_mem A hx _)
  rw [hs, hsq] at h
  exact ((posSemidef_conjTranspose_mul_self (U s)).nonneg.trans (Matrix.le_iff.mpr h)).posSemidef

private lemma map_star_of_positive (A : Alg I) (U : MatrixMap I J)
    (hU : PositiveOnConcreteAlgebra A U) (x : Mat I) (hx : x ∈ A) :
    U xᴴ = (U x)ᴴ := by
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  have hself (y : Mat I) (hy : y ∈ A) (hh : IsSelfAdjoint y) : (U y)ᴴ = U y := by
    have hp := (hU y⁺ (cfcₙ_mem (𝕜' := ℂ) (·⁺ : ℝ → ℝ) hy)
      (CFC.posPart_nonneg y).posSemidef).isHermitian.eq
    have hn := (hU y⁻ (cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hy)
      (CFC.negPart_nonneg y).posSemidef).isHermitian.eq
    rw [← CFC.posPart_sub_negPart y hh, map_sub, conjTranspose_sub, hp, hn]
  have hre : (realPart x : Mat I) ∈ A := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.add_mem hx (A.star_mem' hx)) _
  have him : (imaginaryPart x : Mat I) ∈ A := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.smul_mem (A.sub_mem hx (A.star_mem' hx)) _) _
  have hre' : (realPart x : Mat I)ᴴ = realPart x := (realPart x).property
  have him' : (imaginaryPart x : Mat I)ᴴ = imaginaryPart x := (imaginaryPart x).property
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
  conv_rhs => rw [← realPart_add_I_smul_imaginaryPart x]
  simp only [conjTranspose_add, conjTranspose_smul, hre', him', map_add, map_smul,
    hself _ hre (realPart x).property, hself _ him (imaginaryPart x).property]

private lemma trace_faithful {r d : Mat I} (hr : r.PosDef) (hd : d.PosSemidef)
    (hz : (r * d).trace = 0) : d = 0 := by
  let s := supportPower r (1 / 2)
  have hs : sᴴ = s := supportPower_hermitian _ _
  have hsq : s * s = r := supportPower_half_sq r hr.posSemidef
  have his : supportPower r (-(1 / 2)) * s = 1 := by
    rw [supportPower_neg_mul_half r hr.posSemidef]
    exact supportPower_zero_of_posDef r hr
  have hz' : (s * d * s).trace = 0 := by
    rw [trace_mul_comm (s * d) s, ← mul_assoc, hsq, hz]
  have hd' : s * d * s = 0 :=
    (show (s * d * s).PosSemidef by simpa only [hs] using hd.mul_mul_conjTranspose_same s
    ).trace_eq_zero_iff.mp hz'
  have hsi : s * supportPower r (-(1 / 2)) = 1 := by
    rw [supportPower_half_mul_neg r hr.posSemidef]
    exact supportPower_zero_of_posDef r hr
  calc
    d = (supportPower r (-(1 / 2)) * s) * d * (s * supportPower r (-(1 / 2))) := by
      rw [his, hsi, one_mul, mul_one]
    _ = supportPower r (-(1 / 2)) * (s * d * s) * supportPower r (-(1 / 2)) := by noncomm_ring
    _ = 0 := by rw [hd', mul_zero, zero_mul]

private lemma psd_linear_coefficient (H D : Mat I)
    (h : ∀ t : ℝ, 0 < t → (t • H + (t * t) • D).PosSemidef) : H.PosSemidef := by
  have hp (t : ℝ) (ht : 0 < t) : (H + t • D).PosSemidef := by
    have hs := (h t ht).smul (inv_nonneg.mpr ht.le)
    simpa only [smul_zero, smul_add, smul_smul, inv_mul_cancel₀ ht.ne',
      ← mul_assoc, one_mul, one_smul] using hs
  have hHerm : H.IsHermitian := by
    have h1 := (hp 1 one_pos).isHermitian
    have h2 := (hp 2 (by norm_num)).isHermitian
    have hD : D.IsHermitian := by
      have heq : H + (2 : ℝ) • D - (H + (1 : ℝ) • D) = D := by module
      exact heq ▸ h2.sub h1
    exact (add_sub_cancel_right H ((1 : ℝ) • D)) ▸ (hp 1 one_pos).isHermitian.sub (by simpa using hD)
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v => ?_⟩
  let b := star v ⬝ᵥ (H *ᵥ v)
  let d := star v ⬝ᵥ (D *ᵥ v)
  have hlim : Tendsto (fun t : ℝ => b.re + t * d.re) (𝓝[>] 0) (𝓝 b.re) := by
    have hcont : Continuous (fun t : ℝ => b.re + t * d.re) := by fun_prop
    have hc : ContinuousWithinAt (fun t : ℝ => b.re + t * d.re) (Ioi 0) 0 :=
      hcont.continuousWithinAt
    simpa [ContinuousWithinAt] using hc
  have hRe : 0 ≤ b.re := le_of_tendsto_of_tendsto tendsto_const_nhds hlim <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hv := (hp t ht).dotProduct_mulVec_nonneg v
    rw [add_mulVec, ← Complex.coe_smul, smul_mulVec, dotProduct_add, dotProduct_smul] at hv
    exact (Complex.nonneg_iff.mp hv).1.trans_eq (by simp [b, d, Complex.mul_re])
  have hb : b = star b := by
    dsimp only [b]
    rw [← star_dotProduct_star (H *ᵥ v) (star v), star_star, star_mulVec, ← dotProduct_mulVec, hHerm.eq]
  exact Complex.nonneg_iff.mpr ⟨hRe, (Complex.conj_eq_iff_im.mp hb.symm).symm⟩

private def schwarzDefect (U : MatrixMap I J) (x y : Mat I) : Mat J :=
  U (xᴴ * y) - (U x)ᴴ * U y

private lemma defect_add_left (U : MatrixMap I J) (x y z : Mat I) :
    schwarzDefect U (x + y) z = schwarzDefect U x z + schwarzDefect U y z := by
  simp only [schwarzDefect, conjTranspose_add, add_mul, map_add]
  abel

private lemma defect_add_right (U : MatrixMap I J) (x y z : Mat I) :
    schwarzDefect U x (y + z) = schwarzDefect U x y + schwarzDefect U x z := by
  simp only [schwarzDefect, mul_add, map_add]
  abel

private lemma defect_smul_left (U : MatrixMap I J) (c : ℂ) (x y : Mat I) :
    schwarzDefect U (c • x) y = conj c • schwarzDefect U x y := by
  simp only [schwarzDefect, conjTranspose_smul, smul_mul_assoc, map_smul, smul_sub, starRingEnd_apply]

private lemma defect_smul_right (U : MatrixMap I J) (c : ℂ) (x y : Mat I) :
    schwarzDefect U x (c • y) = c • schwarzDefect U x y := by
  simp only [schwarzDefect, mul_smul_comm, map_smul, smul_sub]

private lemma defect_star (A : Alg I) (U : MatrixMap I J) (hU : SchwarzOn A U)
    {x y : Mat I} (hx : x ∈ A) (hy : y ∈ A) :
    (schwarzDefect U x y)ᴴ = schwarzDefect U y x := by
  rw [schwarzDefect, conjTranspose_sub, ← map_star_of_positive A U (schwarz_positive A U hU)
      (xᴴ * y) (A.mul_mem (A.star_mem' hx) hy)]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, schwarzDefect]

private lemma defect_cross_zero (A : Alg I) (U : MatrixMap I J) (hU : SchwarzOn A U)
    {x y : Mat I} (hx : x ∈ A) (hy : y ∈ A) (hz : schwarzDefect U x x = 0) :
    schwarzDefect U x y = 0 := by
  have hn (z : Mat I) (hza : z ∈ A) :
      (schwarzDefect U x z + schwarzDefect U z x).PosSemidef := by
    apply psd_linear_coefficient _ (schwarzDefect U z z)
    intro t _
    have hp := hU (x + (t : ℂ) • z) (A.add_mem hx (A.smul_mem hza _))
    change (schwarzDefect U (x + (t : ℂ) • z) (x + (t : ℂ) • z)).PosSemidef at hp
    simp only [defect_add_left, defect_add_right, defect_smul_right, defect_smul_left,
      Complex.conj_ofReal, hz, zero_add, smul_add, smul_smul, ← Complex.ofReal_mul] at hp
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_add, add_comm
      ((t : ℂ) • schwarzDefect U x z), add_assoc]
    exact hp
  have hsum (z : Mat I) (hza : z ∈ A) : schwarzDefect U x z + schwarzDefect U z x = 0 := by
    have hneg := hn ((-1 : ℂ) • z) (A.smul_mem hza _)
    rw [defect_smul_left, defect_smul_right, map_neg, map_one, neg_one_smul, neg_one_smul,
      ← neg_add] at hneg
    exact le_antisymm (neg_nonneg.mp hneg.nonneg) (hn z hza).nonneg
  have hI := hsum (Complex.I • y) (A.smul_mem hy _)
  rw [defect_smul_left, defect_smul_right, Complex.conj_I, neg_smul, ← sub_eq_add_neg,
    ← smul_sub] at hI
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
  have hsum' := hsum y hy
  rw [← he, ← two_smul ℂ] at hsum'
  exact (smul_eq_zero.mp hsum').resolve_left (by norm_num)

private def Multiplies (A : Alg I) (U : MatrixMap I J) (x : Mat I) : Prop :=
  ∀ y ∈ A, U (x * y) = U x * U y ∧ U (y * x) = U y * U x

private lemma multiplies_of_defect (A : Alg I) (U : MatrixMap I J) (hU : SchwarzOn A U)
    {x : Mat I} (hx : x ∈ A) (h₁ : schwarzDefect U x x = 0)
    (h₂ : schwarzDefect U xᴴ xᴴ = 0) : Multiplies A U x := by
  have hstar := map_star_of_positive A U (schwarz_positive A U hU)
  intro y hy
  have hl := defect_cross_zero A U hU (A.star_mem' hx) hy h₂
  have hr := defect_cross_zero A U hU hx (A.star_mem' hy) h₁
  have hr' := congrArg conjTranspose hr
  rw [defect_star A U hU hx (A.star_mem' hy), conjTranspose_zero] at hr'
  change schwarzDefect U xᴴ y = 0 at hl
  change schwarzDefect U yᴴ x = 0 at hr'
  exact ⟨by simpa only [schwarzDefect, conjTranspose_conjTranspose, hstar _ hx,
      sub_eq_zero] using hl,
    by simpa only [schwarzDefect, conjTranspose_conjTranspose, hstar _ hy,
      sub_eq_zero] using hr'⟩

-- Multiplication identities for an observable pullback also hold for the state map.
private lemma map_mul_of_adj_multiplies (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hT : AlgebraExtension A B T) (hU : SchwarzOn B (adj T))
    {b : Mat J} (hb : b ∈ B) (hm : Multiplies B (adj T) b) (x : Mat I) :
    T (adj T b * x) = b * T x ∧ T (x * adj T b) = T x * b := by
  have htr (x : Mat I) (y : Mat J) (hy : y ∈ B) :=
    trace_pair_plain T x y (map_star_of_positive B (adj T) (schwarz_positive B (adj T) hU) y hy)
  constructor
  · apply trace_separates B (hT.1 _) (B.mul_mem hb (hT.1 _))
    intro y hy
    rw [htr _ y hy, ← mul_assoc, ← (hm y hy).2, ← htr _ (y * b) (B.mul_mem hy hb), mul_assoc]
  · apply trace_separates B (hT.1 _) (B.mul_mem (hT.1 _) hb)
    intro y hy
    rw [htr _ y hy, ← mul_assoc, trace_mul_comm _ (adj T b), ← mul_assoc, ← (hm y hy).1,
      ← htr _ (b * y) (B.mul_mem hb hy), mul_assoc, trace_mul_comm b, ← mul_assoc]

private lemma adj_comp (T : MatrixMap I J) (R : MatrixMap J K) :
    adj (R.comp T) = (adj T).comp (adj R) := by
  ext z : 1
  apply trace_separates_all
  intro x
  have h := (trace_pair R (T xᴴ) z).trans (trace_pair T xᴴ (adj R z))
  exact (by simpa only [LinearMap.comp_apply, conjTranspose_conjTranspose] using
    (trace_pair (R.comp T) xᴴ z).symm.trans h)

private lemma schwarz_comp (A : Alg I) (B : Alg J) (U : MatrixMap I J) (V : MatrixMap J K)
    (hmap : ∀ x, U x ∈ B) (hU : SchwarzOn A U) (hV : SchwarzOn B V) :
    SchwarzOn A (V.comp U) := by
  intro x hx
  have h₁ := schwarz_positive B V hV _ (B.sub_mem (hmap _) (B.mul_mem (B.star_mem' (hmap x)) (hmap x)))
    (hU x hx)
  rw [map_sub] at h₁
  exact Matrix.le_iff.mp ((Matrix.le_iff.mpr (hV _ (hmap x))).trans (Matrix.le_iff.mpr h₁))

-- Equality in the weighted Schwarz contraction transfers fixed points from states to observables.
private lemma fixed_of_weighted_fixed (A : Alg I) (F : MatrixMap I I)
    (hF : SchwarzOn A (adj F)) {rho x : Mat I} (hrho : rho.PosDef) (hx : x ∈ A)
    (hr : F rho = rho) (hxr : F (x * rho) = x * rho) : adj F x = x := by
  let w := adj F x
  have h₁ : (rho * (xᴴ * w)).trace = (rho * (xᴴ * x)).trace := by
    simpa only [hxr, conjTranspose_mul, hrho.isHermitian.eq, mul_assoc, w] using
      (trace_pair F (x * rho) x).symm
  have h₂ : (rho * (wᴴ * x)).trace = (rho * (xᴴ * x)).trace := by
    have h := congrArg star h₁
    simp only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      hrho.isHermitian.eq] at h
    rwa [trace_mul_comm _ rho, trace_mul_comm (xᴴ * x) rho] at h
  have h₃ : (rho * adj F (xᴴ * x)).trace = (rho * (xᴴ * x)).trace := by
    simpa only [hr, hrho.isHermitian.eq] using (trace_pair F rho (xᴴ * x)).symm
  have hD : (adj F (xᴴ * x) - wᴴ * w).PosSemidef := hF x hx
  have hE := posSemidef_conjTranspose_mul_self (w - x)
  have hsum : (rho * ((w - x)ᴴ * (w - x))).trace +
      (rho * (adj F (xᴴ * x) - wᴴ * w)).trace = 0 := by
    simp only [conjTranspose_sub, mul_sub, sub_mul, trace_sub, h₁, h₂, h₃]
    abel
  have hzero : (rho * ((w - x)ᴴ * (w - x))).trace = 0 := by
    have he := trace_mul_nonneg_of_posSemidef hrho.posSemidef hE
    have hd := trace_mul_nonneg_of_posSemidef hrho.posSemidef hD
    apply le_antisymm _ he
    calc
      (rho * ((w - x)ᴴ * (w - x))).trace = (rho * ((w - x)ᴴ * (w - x))).trace + 0 :=
        (add_zero _).symm
      _ ≤ (rho * ((w - x)ᴴ * (w - x))).trace + (rho * (adj F (xᴴ * x) - wᴴ * w)).trace :=
        add_le_add_right hd _
      _ = 0 := hsum
  exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp (trace_faithful hrho hE hzero))

private def Matched (T : MatrixMap I J) (R : MatrixMap J I) (a : Mat I) (b : Mat J) : Prop :=
  adj R a = b ∧ adj T b = a

private lemma matched_multiplies (A : Alg I) (B : Alg J) (T : MatrixMap I J) (R : MatrixMap J I)
    (hT : AlgebraExtension A B T) (hR : AlgebraExtension B A R)
    (hU : SchwarzOn B (adj T)) (hV : SchwarzOn A (adj R))
    {rho : Mat I} (hrho : rho.PosDef) (ht : (T rho).PosDef) (hrec : R (T rho) = rho)
    {a : Mat I} {b : Mat J} (hab : Matched T R a b) :
    Multiplies A (adj R) a ∧ Multiplies B (adj T) b := by
  obtain ⟨hv, hu⟩ := hab
  have ha : a ∈ A := hu ▸ hT.2 b
  have hb : b ∈ B := hv ▸ hR.2 a
  have hVs := map_star_of_positive A (adj R) (schwarz_positive A _ hV)
  have hUs := map_star_of_positive B (adj T) (schwarz_positive B _ hU)
  have hzero (a : Mat I) (b : Mat J) (ha : a ∈ A) (hb : b ∈ B)
      (hv : adj R a = b) (hu : adj T b = a) :
      schwarzDefect (adj R) a a = 0 ∧ schwarzDefect (adj T) b b = 0 := by
    have hposV : (schwarzDefect (adj R) a a).PosSemidef := hV a ha
    have hposU : (schwarzDefect (adj T) b b).PosSemidef := hU b hb
    have hr := trace_pair_plain R (T rho) (aᴴ * a) (hVs _ (A.mul_mem (A.star_mem' ha) ha))
    have ht' := trace_pair_plain T rho (bᴴ * b) (hUs _ (B.mul_mem (B.star_mem' hb) hb))
    have heq : ((T rho) * schwarzDefect (adj R) a a).trace =
        - (rho * schwarzDefect (adj T) b b).trace := by
      simp only [schwarzDefect, hv, hu, mul_sub, trace_sub, neg_sub]
      rw [trace_mul_comm (T rho) (adj R (aᴴ * a)), ← hr, hrec, trace_mul_comm (aᴴ * a) rho,
        trace_mul_comm rho (adj T (bᴴ * b)), ← ht', trace_mul_comm (bᴴ * b) (T rho)]
    have hpV := trace_mul_nonneg_of_posSemidef ht.posSemidef hposV
    have hpU := trace_mul_nonneg_of_posSemidef hrho.posSemidef hposU
    have hzV := le_antisymm (heq ▸ neg_nonpos.mpr hpU) hpV
    have hzU := le_antisymm (neg_nonneg.mp (heq ▸ hpV)) hpU
    exact ⟨trace_faithful ht hposV hzV, trace_faithful hrho hposU hzU⟩
  have h₁ := hzero a b ha hb hv hu
  have h₂ := hzero aᴴ bᴴ (A.star_mem' ha) (B.star_mem' hb)
    (by rw [hVs a ha, hv]) (by rw [hUs b hb, hu])
  exact ⟨multiplies_of_defect A _ hV ha h₁.1 h₂.1, multiplies_of_defect B _ hU hb h₁.2 h₂.2⟩

-- The relative multiplication operators on the two matrix spaces preserve matched pairs.
private lemma matched_step (A : Alg I) (B : Alg J) (T : MatrixMap I J) (R : MatrixMap J I)
    (hT : AlgebraExtension A B T) (hR : AlgebraExtension B A R)
    (hU : SchwarzOn B (adj T)) (hV : SchwarzOn A (adj R))
    {rho sigma : Mat I} (hrA : rho ∈ A) (hsA : sigma ∈ A)
    (hrho : rho.PosDef) (ht : (T rho).PosDef) (hr : R (T rho) = rho) (hs : R (T sigma) = sigma)
    {a : Mat I} {b : Mat J} (hab : Matched T R a b) :
    Matched T R (sigma * a * supportPower rho (-1)) (T sigma * b * supportPower (T rho) (-1)) := by
  obtain ⟨hmR, hmT⟩ := matched_multiplies A B T R hT hR hU hV hrho ht hr hab
  have ha : a ∈ A := hab.2 ▸ hT.2 b
  have hb : b ∈ B := hab.1 ▸ hR.2 a
  have hTab := map_mul_of_adj_multiplies A B T hT hU hb hmT
  have hRab := map_mul_of_adj_multiplies B A R hR hV ha hmR
  have hsig : T (sigma * a) = T sigma * b := by simpa only [hab.2] using (hTab sigma).2
  have hfix : R (T (sigma * a)) = sigma * a := by rw [hsig, ← hab.1, (hRab (T sigma)).2, hs]
  let x := sigma * a * supportPower rho (-1)
  let y := T sigma * b * supportPower (T rho) (-1)
  have hxA : x ∈ A := A.mul_mem (A.mul_mem hsA ha) (supportPower_mem A hrA _)
  have hxr : x * rho = sigma * a := by
    rw [show x = sigma * a * supportPower rho (-1) from rfl, mul_assoc, supportPower_inv_mul rho hrho, mul_one]
  have hyr : y * T rho = T sigma * b := by
    rw [show y = T sigma * b * supportPower (T rho) (-1) from rfl, mul_assoc,
      supportPower_inv_mul (T rho) ht, mul_one]
  have hf : SchwarzOn A (adj (R.comp T)) := by
    rw [adj_comp]
    exact schwarz_comp A B (adj R) (adj T) hR.2 hV hU
  have hxfix := fixed_of_weighted_fixed A (R.comp T) hf hrho hxA hr
    (by simpa only [LinearMap.comp_apply, hxr] using hfix)
  rw [adj_comp, LinearMap.comp_apply] at hxfix
  have hpair : Matched T R x (adj R x) := ⟨rfl, hxfix⟩
  have hm := (matched_multiplies A B T R hT hR hU hV hrho ht hr hpair).2
  have h := (map_mul_of_adj_multiplies A B T hT hU (hR.2 x) hm rho).1
  change T (adj T (adj R x) * rho) = adj R x * T rho at h
  rw [hxfix, hxr, hsig, ← hyr] at h
  have hxy : adj R x = y := by
    have h' := congrArg (· * supportPower (T rho) (-1)) h.symm
    have ht' : T rho * supportPower (T rho) (-1) = 1 := by
      simpa only [add_neg_cancel, supportPower_one _ ht.isHermitian, supportPower_zero_of_posDef _ ht]
        using supportPower_mul (T rho) ht.posSemidef 1 (-1)
    simpa only [mul_assoc, ht', mul_one] using h'
  refine ⟨hxy, ?_⟩
  change adj T y = x
  rw [← hxy, hxfix]

private def relativeEval (p : ℝ[X]) (s r : Mat I) : Mat I :=
  p.sum (fun n c => (c : ℂ) • (s ^ n * (supportPower r (-1)) ^ n))

private def scalarPower (a x : ℝ) : ℝ := if x = 0 then 0 else x ^ a

private lemma mixed_spectral_coordinates {s r : Mat I} (hs : s.IsHermitian) (hr : r.IsHermitian)
    (f g : ℝ → ℝ) (i j : I) :
    let U : Mat I := hs.eigenvectorUnitary
    let V : Mat I := hr.eigenvectorUnitary
    (Uᴴ * (cfc f s * cfc g r) * V) i j =
      ((f (hs.eigenvalues i) * g (hr.eigenvalues j) : ℝ) : ℂ) * (Uᴴ * V) i j := by
  dsimp only
  let U : Mat I := hs.eigenvectorUnitary
  let V : Mat I := hr.eigenvectorUnitary
  let D := diagonal (fun i => (f (hs.eigenvalues i) : ℂ))
  let E := diagonal (fun i => (g (hr.eigenvalues i) : ℂ))
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hs.eigenvectorUnitary
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hr.eigenvectorUnitary
  have hf : cfc f s = U * D * Uᴴ := by rw [hs.cfc_eq, IsHermitian.cfc]; rfl
  have hg : cfc g r = V * E * Vᴴ := by rw [hr.cfc_eq, IsHermitian.cfc]; rfl
  change (Uᴴ * (cfc f s * cfc g r) * V) i j = _
  rw [hf, hg]
  have h : Uᴴ * ((U * D * Uᴴ) * (V * E * Vᴴ)) * V = D * (Uᴴ * V) * E := by
    calc
      _ = (Uᴴ * U) * D * (Uᴴ * V) * E * (Vᴴ * V) := by noncomm_ring
      _ = _ := by rw [hU, hV, one_mul, mul_one]
  rw [h]
  simp only [D, E, mul_diagonal, diagonal_mul, Complex.ofReal_mul]
  ring

private lemma scalarPower_rel (a x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    scalarPower a (x * y⁻¹) = scalarPower a x * scalarPower (-a) y := by
  by_cases h : x = 0
  · simp [h, scalarPower]
  · simp only [scalarPower, if_neg h, if_neg hy.ne', if_neg (mul_ne_zero h (inv_ne_zero hy.ne'))]
    rw [Real.mul_rpow hx (inv_nonneg.mpr hy.le), Real.inv_rpow hy.le, Real.rpow_neg hy.le]

private lemma relativeEval_eq {s r : Mat I} (hs : s.PosSemidef) (hr : r.PosDef)
    (p : ℝ[X]) (t : ℝ)
    (hp : ∀ i j, p.eval (hs.isHermitian.eigenvalues i * (hr.isHermitian.eigenvalues j)⁻¹) =
      scalarPower t (hs.isHermitian.eigenvalues i * (hr.isHermitian.eigenvalues j)⁻¹)) :
    relativeEval p s r = supportPower s t * supportPower r (-t) := by
  let U : Mat I := hs.isHermitian.eigenvectorUnitary
  let V : Mat I := hr.isHermitian.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hs.isHermitian.eigenvectorUnitary
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hr.isHermitian.eigenvectorUnitary
  suffices H : Uᴴ * relativeEval p s r * V = Uᴴ * (supportPower s t * supportPower r (-t)) * V by
    have hcancel (X : Mat I) : U * (Uᴴ * X * V) * Vᴴ = X := by
      calc
        _ = (U * Uᴴ) * X * (V * Vᴴ) := by noncomm_ring
        _ = X := by rw [hU, hV, one_mul, mul_one]
    exact (hcancel _).symm.trans ((congrArg (fun X => U * X * Vᴴ) H).trans (hcancel _))
  ext i j
  change (Uᴴ * relativeEval p s r * V) i j = (Uᴴ * (cfc (scalarPower t) s * cfc (scalarPower (-t)) r) * V) i j
  rw [mixed_spectral_coordinates hs.isHermitian hr.isHermitian]
  let x := hs.isHermitian.eigenvalues i
  let y := hr.isHermitian.eigenvalues j
  have hy : 0 < y := hr.eigenvalues_pos j
  have hx : 0 ≤ x := hs.eigenvalues_nonneg i
  change _ = ((scalarPower t x * scalarPower (-t) y : ℝ) : ℂ) * (Uᴴ * V) i j
  rw [← scalarPower_rel t x y hx hy, ← hp i j, Polynomial.eval_eq_sum]
  simp only [relativeEval, Polynomial.sum, Matrix.mul_sum, Matrix.sum_apply,
    Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  have hpow : (supportPower r (-1)) ^ n = cfc (fun y => (scalarPower (-1) y) ^ n) r :=
    (cfc_pow _ n r (r.finite_real_spectrum.continuousOn _)).symm
  have hpowS : cfc (fun z : ℝ => z ^ n) s = s ^ n := cfc_pow_id s n hs.isHermitian.isSelfAdjoint
  rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, hpow, ← hpowS,
    mixed_spectral_coordinates hs.isHermitian hr.isHermitian]
  have hyInv : scalarPower (-1) y = y⁻¹ := by simp [scalarPower, hy.ne', Real.rpow_neg_one]
  change (↑(p.coeff n) : ℂ) •
    ((↑(x ^ n * (scalarPower (-1) y) ^ n) : ℂ) * (Uᴴ * V) i j) =
      (↑(p.coeff n * (x * y⁻¹) ^ n) : ℂ) * (Uᴴ * V) i j
  simp [hyInv, mul_pow, mul_assoc]

-- One interpolating polynomial works for both finite relative spectra.
private lemma matched_powers (A : Alg I) (B : Alg J) (T : MatrixMap I J) (R : MatrixMap J I)
    (hT : AlgebraExtension A B T) (hR : AlgebraExtension B A R)
    (hU : SchwarzOn B (adj T)) (hV : SchwarzOn A (adj R))
    (hu1 : adj T 1 = 1) (hv1 : adj R 1 = 1)
    {rho sigma : Mat I} (hrA : rho ∈ A) (hsA : sigma ∈ A)
    (hrho : rho.PosDef) (ht : (T rho).PosDef) (hsp : sigma.PosSemidef) (htsp : (T sigma).PosSemidef)
    (hr : R (T rho) = rho) (hs : R (T sigma) = sigma) (t : ℝ) :
    Matched T R (supportPower sigma t * supportPower rho (-t))
      (supportPower (T sigma) t * supportPower (T rho) (-t)) := by
  classical
  let x (a : I × I) := hsp.isHermitian.eigenvalues a.1 * (hrho.isHermitian.eigenvalues a.2)⁻¹
  let y (b : J × J) := htsp.isHermitian.eigenvalues b.1 * (ht.isHermitian.eigenvalues b.2)⁻¹
  let nodes := Finset.univ.image x ∪ Finset.univ.image y
  let p := Lagrange.interpolate nodes id (scalarPower t)
  have hx (i j : I) : p.eval (x (i, j)) = scalarPower t (x (i, j)) :=
    Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => h) (by
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
  have hy (i j : J) : p.eval (y (i, j)) = scalarPower t (y (i, j)) :=
    Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => h) (by
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
  rw [← relativeEval_eq hsp hrho p t hx, ← relativeEval_eq htsp ht p t hy]
  have hrec (n : ℕ) : Matched T R (sigma ^ n * (supportPower rho (-1)) ^ n)
      ((T sigma) ^ n * (supportPower (T rho) (-1)) ^ n) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using (show Matched T R 1 1 from ⟨hv1, hu1⟩)
    | succ n ih =>
      simpa only [pow_succ' sigma, pow_succ' (T sigma), pow_succ (supportPower rho (-1)),
        pow_succ (supportPower (T rho) (-1)), mul_assoc] using
        matched_step A B T R hT hR hU hV hrA hsA hrho ht hr hs ih
  exact ⟨by simp only [relativeEval, Polynomial.sum, map_sum, map_smul, fun n => (hrec n).1],
    by simp only [relativeEval, Polynomial.sum, map_sum, map_smul, fun n => (hrec n).2]⟩

private def sandwich (r : Mat I) : MatrixMap I I := LinearMap.mulLeftRight ℂ (r, r)

private def dual (T : MatrixMap I J) (r : Mat I) : MatrixMap I J :=
  (sandwich (supportPower (T r) (-(1 / 2)))).comp (T.comp (sandwich (supportPower r (1 / 2))))

private lemma adj_sandwich (s : Mat I) (hs : s.IsHermitian) : adj (sandwich s) = sandwich s := by
  ext y : 1
  apply trace_separates_all
  intro x
  have h := trace_pair (sandwich s) xᴴ y
  change ((s * xᴴ * s)ᴴ * y).trace = (xᴴᴴ * adj (sandwich s) y).trace at h
  change (x * adj (sandwich s) y).trace = (x * (s * y * s)).trace
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hs.eq] at h
  rw [← h]
  calc
    _ = (s * (x * s * y)).trace := by simp only [mul_assoc]
    _ = ((x * s * y) * s).trace := trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

private lemma adj_dual (T : MatrixMap I J) (r : Mat I) (y : Mat J) :
    adj (dual T r) y = supportPower r (1 / 2) *
      adj T (supportPower (T r) (-(1 / 2)) * y * supportPower (T r) (-(1 / 2))) * supportPower r (1 / 2) := by
  rw [dual, adj_comp, adj_comp, adj_sandwich _ (supportPower_hermitian _ _),
    adj_sandwich _ (supportPower_hermitian _ _)]
  rfl

private lemma inverse_sandwich_self (x : Mat I) (hx : x.PosSemidef) :
    supportPower x (-(1 / 2)) * x * supportPower x (-(1 / 2)) = supp x := by
  let N := supportPower x (-(1 / 2))
  let H := supportPower x (1 / 2)
  calc
    _ = N * (H * H) * N := by rw [show H * H = x from supportPower_half_sq x hx]
    _ = (N * H) * (H * N) := by noncomm_ring
    _ = supp x := by rw [supportPower_neg_mul_half x hx, supportPower_half_mul_neg x hx, supp_idempotent x hx]

private lemma supp_mul_self (x : Mat I) (hx : x.PosSemidef) : supp x * x = x := by
  simpa only [supportPower_one x hx.isHermitian] using supp_mul_power x hx 1

private lemma self_mul_supp (x : Mat I) (hx : x.PosSemidef) : x * supp x = x := by
  simpa only [supportPower_one x hx.isHermitian] using power_mul_supp x hx 1

private lemma projection_pos {p : Mat I} (hp : p.IsHermitian) (h : p * p = p) : p.PosSemidef := by
  simpa only [hp.eq, h] using posSemidef_conjTranspose_mul_self p

private lemma projection_compl_pos {p : Mat I} (hp : p.IsHermitian) (h : p * p = p) : (1 - p).PosSemidef := by
  refine projection_pos (isHermitian_one.sub hp) ?_
  simp only [sub_mul, mul_sub, one_mul, mul_one, h, sub_self, sub_zero]

private lemma dual_reconstruct (B : Alg J) (T : MatrixMap I J)
    (hU : SchwarzOn B (adj T)) (hU1 : adj T 1 = 1)
    {sigma : Mat I} (hs : sigma.PosSemidef) (hts : (T sigma).PosSemidef) (hB : T sigma ∈ B) :
    adj (dual T sigma) (T sigma) = sigma := by
  let sh := supportPower sigma (1 / 2)
  let p := supp (T sigma)
  let d := adj T (1 - p)
  have hpB : p ∈ B := supportPower_mem B hB _
  have h1p : 1 - p ∈ B := B.sub_mem B.one_mem hpB
  have hd : d.PosSemidef := schwarz_positive B _ hU _ h1p
    (projection_compl_pos (supportPower_hermitian _ _) (supp_idempotent _ hts))
  have hsh : sh.IsHermitian := supportPower_hermitian _ _
  have hsq : sh * sh = sigma := supportPower_half_sq sigma hs
  have ht := trace_pair_plain T sigma (1 - p)
    (map_star_of_positive B _ (schwarz_positive B _ hU) _ h1p)
  rw [sub_mul, one_mul, supp_mul_self _ hts, sub_self, trace_zero] at ht
  have hzero : (sh * d * sh).trace = 0 := by rw [trace_mul_comm (sh * d) sh, ← mul_assoc, hsq, trace_mul_comm, ← ht]
  have hzd : sh * d * sh = 0 :=
    (show (sh * d * sh).PosSemidef by simpa only [hsh.eq] using hd.mul_mul_conjTranspose_same sh
    ).trace_eq_zero_iff.mp hzero
  change sh * adj T (1 - p) * sh = 0 at hzd
  rw [map_sub, hU1, mul_sub, mul_one, sub_mul, hsq, sub_eq_zero] at hzd
  rw [adj_dual, inverse_sandwich_self _ hts]
  exact hzd.symm

private lemma compress_dual_at_supp (T : MatrixMap I J) {sigma : Mat I}
    (hs : sigma.PosSemidef) (ht : (T sigma).PosSemidef) :
    dual T sigma (supp sigma) = supp (T sigma) := by
  change supportPower (T sigma) (-(1 / 2)) *
      T (supportPower sigma (1 / 2) * supp sigma * supportPower sigma (1 / 2)) *
      supportPower (T sigma) (-(1 / 2)) = _
  rw [power_mul_supp _ hs, supportPower_half_sq _ hs, inverse_sandwich_self _ ht]

private lemma projection_le_of_compress {p X : Mat I} (hp : p.IsHermitian) (hp' : p * p = p)
    (hX : X.PosSemidef) (hX' : (1 - X).PosSemidef) (hcomp : p * X * p = p) :
    (X - p).PosSemidef := by
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX'.nonneg
  rw [Matrix.star_eq_conjTranspose] at hc
  have hz : p * (1 - X) * p = 0 := by rw [mul_sub, mul_one, sub_mul, hp', hcomp, sub_self]
  have hcp : c * p = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, hp.eq]
    calc
      _ = p * (cᴴ * c) * p := by noncomm_ring
      _ = 0 := by rw [← hc, hz]
  have hXp : X * p = p := by
    have h : (1 - X) * p = 0 := by rw [hc, mul_assoc, hcp, mul_zero]
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h
  have hpX : p * X = p := by
    simpa only [conjTranspose_mul, hp.eq, hX.isHermitian.eq] using congrArg conjTranspose hXp
  have h : (1 - p) * X * (1 - p) = X - p := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hpX, hXp, hp', sub_self, sub_zero]
  have hs : (1 - p)ᴴ = 1 - p := (isHermitian_one.sub hp).eq
  have hps := hX.mul_mul_conjTranspose_same (1 - p)
  rw [hs, h] at hps
  exact hps

private lemma dual_compression_of_relative_half (A : Alg I) (B : Alg J)
    (T : MatrixMap I J) (hT : AlgebraExtension A B T) (hU : SchwarzOn B (adj T))
    {sigma rho : Mat I} (hrho : rho.PosDef) (hs' : (T sigma).PosSemidef)
    {w : Mat I} {w' : Mat J}
    (hw : w = supportPower sigma (1 / 2) * supportPower rho (-(1 / 2)))
    (hw' : w' = supportPower (T sigma) (1 / 2) * supportPower (T rho) (-(1 / 2)))
    (hpull : adj T w' = w) (hw'B : w' ∈ B)
    (hm : Multiplies B (adj T) w') (hm' : Multiplies B (adj T) w'ᴴ) (a : Mat I) :
    dual T sigma a = supp (T sigma) * dual T rho a * supp (T sigma) := by
  let H := supportPower rho (1 / 2)
  let N := supportPower rho (-(1 / 2))
  let L := supportPower sigma (1 / 2)
  let H' := supportPower (T sigma) (1 / 2)
  let N' := supportPower (T sigma) (-(1 / 2))
  let M' := supportPower (T rho) (-(1 / 2))
  let p := supp (T sigma)
  change w = L * N at hw
  change w' = H' * M' at hw'
  have hNH : N * H = 1 := by
    rw [show N * H = supp rho from supportPower_neg_mul_half rho hrho.posSemidef]
    exact supportPower_zero_of_posDef rho hrho
  have hHN : H * N = 1 := by
    rw [show H * N = supp rho from supportPower_half_mul_neg rho hrho.posSemidef]
    exact supportPower_zero_of_posDef rho hrho
  have hN : Nᴴ = N := supportPower_hermitian _ _
  have hL : Lᴴ = L := supportPower_hermitian _ _
  have hws : wᴴ = N * L := by rw [hw, conjTranspose_mul, hN, hL]
  have hd : L * a * L = w * (H * a * H) * wᴴ := by
    rw [hws, hw]
    calc
      _ = L * (N * H) * a * (H * N) * L := by rw [hNH, hHN, mul_one, mul_one]
      _ = _ := by noncomm_ring
  have hleft := (map_mul_of_adj_multiplies A B T hT hU hw'B hm ((H * a * H) * wᴴ)).1
  have hright := (map_mul_of_adj_multiplies A B T hT hU (B.star_mem' hw'B) hm' (H * a * H)).2
  have hpull' : adj T w'ᴴ = wᴴ := by
    rw [map_star_of_positive B (adj T) (schwarz_positive B _ hU) w' hw'B, hpull]
  change T (adj T w' * ((H * a * H) * wᴴ)) = _ at hleft
  change T ((H * a * H) * adj T w'ᴴ) = _ at hright
  rw [hpull] at hleft
  rw [hpull'] at hright
  have hleft' : N' * w' = p * M' := by
    rw [hw', ← mul_assoc, show N' * H' = p from supportPower_neg_mul_half _ hs']
  have hright' : w'ᴴ * N' = M' * p := by
    have hNs : N'ᴴ = N' := supportPower_hermitian _ _
    have hMs : M'ᴴ = M' := supportPower_hermitian _ _
    have hps : pᴴ = p := supportPower_hermitian _ _
    simpa only [conjTranspose_mul, hNs, hMs, hps] using congrArg conjTranspose hleft'
  change N' * T (L * a * L) * N' = p * (M' * T (H * a * H) * M') * p
  rw [hd, mul_assoc w, hleft, hright]
  calc
    _ = (N' * w') * T (H * a * H) * (w'ᴴ * N') := by noncomm_ring
    _ = _ := by rw [hleft', hright']; noncomm_ring

private lemma trace_compression {p X Y : Mat I} (h₁ : p * Y = Y) (h₂ : Y * p = Y) :
    ((p * X * p) * Y).trace = (X * Y).trace := by
  rw [mul_assoc (p * X) p Y, h₁, mul_assoc p X Y, trace_mul_comm p, mul_assoc X Y p, h₂]

private lemma dual_range (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hT : AlgebraExtension A B T) (r : Mat I) (x : Mat I) : dual T r x ∈ B := by
  have hm := supportPower_mem B (hT.1 r) (-(1 / 2))
  exact B.mul_mem (B.mul_mem hm (hT.1 _)) hm

private lemma adj_dual_range (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hT : AlgebraExtension A B T) {r : Mat I} (hr : r ∈ A) (y : Mat J) : adj (dual T r) y ∈ A := by
  rw [adj_dual]
  have hm := supportPower_mem A hr (1 / 2)
  exact A.mul_mem (A.mul_mem hm (hT.2 _)) hm

private lemma projection_multiplies (A : Alg I) (U : MatrixMap I J) (hU : SchwarzOn A U)
    {p : Mat I} (hpA : p ∈ A) (hp : p.IsHermitian) (hpp : p * p = p) (hUp : U p * U p = U p) :
    Multiplies A U p := by
  have hUpH : (U p)ᴴ = U p := by
    have := map_star_of_positive A U (schwarz_positive A U hU) p hpA
    rwa [hp.eq, eq_comm] at this
  have hz : schwarzDefect U p p = 0 := by simp only [schwarzDefect, hp.eq, hpp, hUpH, hUp, sub_self]
  exact multiplies_of_defect A U hU hpA hz (by simpa only [hp.eq] using hz)

private lemma compress_of_multiplies (A : Alg I) (U : MatrixMap I J)
    {p a : Mat I} (hpA : p ∈ A) (ha : a ∈ A) (hm : Multiplies A U p) :
    U (p * a * p) = U p * U a * U p := by
  rw [(hm (p * a) (A.mul_mem hpA ha)).2, (hm a ha).1]

private lemma stateMap_positive (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hT : AlgebraExtension A B T) (hU : SchwarzOn B (adj T)) : PositiveOnConcreteAlgebra A T := by
  have hmap (x : Mat I) : channelAdjoint (adj T) x ∈ B := by
    change adj (adj T) x ∈ B
    rw [adj_adj]
    exact hT.1 x
  intro x _ hx
  have h := channelAdjoint_posSemidef B (adj T) hmap (schwarz_positive B _ hU) hx
  change (adj (adj T) x).PosSemidef at h
  simpa only [adj_adj] using h

set_option maxHeartbeats 2000000 in
-- Corollary 2, with both state-dual maps represented on ambient matrices.
theorem solution [Nonempty I] [Nonempty J] (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (S : Set (Mat I)) (rho : Mat I) (h : Conditions A B T S rho) :
    FamilyReversible A B T S ↔
      ∀ sigma ∈ S, ∀ a ∈ supportCorner A (supp sigma), stateDual T sigma a = stateDual T rho a := by
  obtain ⟨hT, hS, hrS, hrp, hTrp, ⟨hU1, hU⟩, ⟨hD1, hD⟩⟩ := h
  have hrA := (hS rho hrS).1
  change adj T 1 = 1 at hU1
  change SchwarzOn B (adj T) at hU
  change dual T rho 1 = 1 at hD1
  change SchwarzOn A (dual T rho) at hD
  have hTpos := stateMap_positive A B T hT hU
  constructor
  · rintro ⟨R, hR, ⟨hV1, hV⟩, hrec⟩ sigma hsS a ha
    change adj R 1 = 1 at hV1
    change SchwarzOn A (adj R) at hV
    obtain ⟨hsA, hsP, _⟩ := hS sigma hsS
    have htP := hTpos sigma hsA hsP
    let q := supp sigma
    let p := supp (T sigma)
    have hqA : q ∈ A := supportPower_mem A hsA _
    have hpB : p ∈ B := supportPower_mem B (hT.1 sigma) _
    have hp : p.IsHermitian := supportPower_hermitian _ _
    have hq : q.IsHermitian := supportPower_hermitian _ _
    have hpp : p * p = p := supp_idempotent _ htP
    have hqq : q * q = q := supp_idempotent _ hsP
    have hpow := matched_powers A B T R hT hR hU hV hU1 hV1 hrA hsA hrp hTrp hsP htP
      (hrec rho hrS) (hrec sigma hsS)
    have hqp : Matched T R q p := by
      simpa only [neg_zero, supportPower_zero_of_posDef _ hrp, supportPower_zero_of_posDef _ hTrp,
        mul_one, q, p, supp] using hpow 0
    let w := supportPower sigma (1 / 2) * supportPower rho (-(1 / 2))
    let w' := supportPower (T sigma) (1 / 2) * supportPower (T rho) (-(1 / 2))
    have hw : Matched T R w w' := hpow (1 / 2)
    have hw'B : w' ∈ B := hw.1 ▸ hR.2 w
    have hwA : w ∈ A := hw.2 ▸ hT.2 w'
    have hwstar : Matched T R wᴴ w'ᴴ :=
      ⟨by rw [map_star_of_positive A _ (schwarz_positive A _ hV) w hwA, hw.1],
       by rw [map_star_of_positive B _ (schwarz_positive B _ hU) w' hw'B, hw.2]⟩
    have hmult {x : Mat I} {y : Mat J} (hxy : Matched T R x y) :=
      matched_multiplies A B T R hT hR hU hV hrp hTrp (hrec rho hrS) hxy
    have hcompare := dual_compression_of_relative_half A B T hT hU hrp htP
      (rfl : w = _) (rfl : w' = _) hw.2 hw'B (hmult hw).2 (hmult hwstar).2
    have hcomp : p * dual T rho q * p = p := (hcompare q).symm.trans (compress_dual_at_supp T hsP htP)
    have hdP := schwarz_positive A (dual T rho) hD q hqA (projection_pos hq hqq)
    have hdP' := schwarz_positive A (dual T rho) hD (1 - q) (A.sub_mem A.one_mem hqA)
      (projection_compl_pos hq hqq)
    rw [map_sub, hD1] at hdP'
    have hdqp := projection_le_of_compress hp hpp hdP hdP' hcomp
    have htrace := trace_pair (dual T rho) q (T rho)
    rw [dual_reconstruct B T hU hU1 hrp.posSemidef hTrp.posSemidef (hT.1 rho),
      hq.eq, hdP.isHermitian.eq] at htrace
    have htrace' := trace_pair_plain T rho p
      (map_star_of_positive B _ (schwarz_positive B _ hU) p hpB)
    rw [hqp.2] at htrace'
    have heq : dual T rho q = p := by
      apply sub_eq_zero.mp (trace_faithful hTrp hdqp ?_)
      rw [mul_sub, trace_sub, sub_eq_zero, trace_mul_comm (T rho) (dual T rho q),
        trace_mul_comm (T rho) p, htrace, htrace']
    have hm := projection_multiplies A (dual T rho) hD hqA hq hqq (by rw [heq, hpp])
    change dual T sigma a = dual T rho a
    have ha' : a ∈ A ∧ q * a * q = a := ha
    rw [hcompare a]
    change p * dual T rho a * p = dual T rho a
    rw [← heq, ← compress_of_multiplies A _ hqA ha'.1 hm, ha'.2]
  · intro hEq
    let R := adj (dual T rho)
    refine ⟨R, ⟨adj_dual_range A B T hT hrA, ?_⟩, ?_, ?_⟩
    · intro a
      change adj (adj (dual T rho)) a ∈ B
      rw [adj_adj]
      exact dual_range A B T hT rho a
    · change adj (adj (dual T rho)) 1 = 1 ∧ SchwarzOn A (adj (adj (dual T rho)))
      rw [adj_adj]
      exact ⟨hD1, hD⟩
    · intro sigma hsS
      obtain ⟨hsA, hsP, _⟩ := hS sigma hsS
      have htP := hTpos sigma hsA hsP
      let q := supp sigma
      let p := supp (T sigma)
      have hqA : q ∈ A := supportPower_mem A hsA _
      have hp : p.IsHermitian := supportPower_hermitian _ _
      have hq : q.IsHermitian := supportPower_hermitian _ _
      have hpp : p * p = p := supp_idempotent _ htP
      have hqq : q * q = q := supp_idempotent _ hsP
      have hcorner (a : Mat I) (ha : a ∈ A) : q * a * q ∈ supportCorner A q :=
        ⟨A.mul_mem (A.mul_mem hqA ha) hqA, by
          calc
            q * (q * a * q) * q = (q * q) * a * (q * q) := by noncomm_ring
            _ = q * a * q := by rw [hqq]⟩
      have heq : dual T rho q = p := by
        have he : dual T sigma q = dual T rho q := hEq sigma hsS q ⟨hqA, by rw [hqq, hqq]⟩
        exact he.symm.trans (compress_dual_at_supp T hsP htP)
      have hm := projection_multiplies A (dual T rho) hD hqA hq hqq (by rw [heq, hpp])
      apply trace_separates A (adj_dual_range A B T hT hrA _) hsA
      intro z hz
      let a := zᴴ
      have ha : a ∈ A := A.star_mem' hz
      have he : dual T sigma (q * a * q) = dual T rho (q * a * q) := hEq sigma hsS _ (hcorner a ha)
      have htr := trace_pair (dual T sigma) (q * a * q) (T sigma)
      rw [he, compress_of_multiplies A _ hqA ha hm, heq,
        dual_reconstruct B T hU hU1 hsP htP (hT.1 sigma)] at htr
      simp only [conjTranspose_mul, hp.eq, hq.eq, mul_assoc] at htr
      have hzs : aᴴ = z := conjTranspose_conjTranspose z
      rw [hzs] at htr
      calc
        (z * R (T sigma)).trace = ((dual T rho a)ᴴ * T sigma).trace := by
          simpa only [hzs] using (trace_pair (dual T rho) a (T sigma)).symm
        _ = ((p * (dual T rho a)ᴴ * p) * T sigma).trace :=
          (trace_compression (supp_mul_self _ htP) (self_mul_supp _ htP)).symm
        _ = ((q * z * q) * sigma).trace := by simpa only [mul_assoc] using htr
        _ = (z * sigma).trace := trace_compression (supp_mul_self _ hsP) (self_mul_supp _ hsP)

end
