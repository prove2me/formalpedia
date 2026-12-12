-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P31.corollary1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:21:58.771578+00:00
-- url     : https://prove2.me/submissions/68ff4e42-49bc-4fc0-907c-3876d7285863

import Definitions.hex_ea.hex_a8.Def_QAlgorithms_Papers_Independent_Bridge50_P31

noncomputable section

open Matrix Filter Set Polynomial
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Topology
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Dependency50.P21 (channelAdjoint spectralFunction)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Support50.P12
  (Alg AlgebraExtension AlgebraDensity PositiveOnConcreteAlgebra cpow supp)
open QAlgorithms.Papers.Independent.Bridge50.P31
  (Conditions FamilyReversible SchwarzOn saturation)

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

-- Faithfulness makes both Schwarz inequalities equalities on fixed observables.
private lemma fixed_multiplies (A : Alg I) (F : MatrixMap I I)
    (hF : SchwarzOn A (adj F)) {rho x : Mat I} (hrho : rho.PosDef)
    (hr : F rho = rho) (hx : x ∈ A) (hfix : adj F x = x) : Multiplies A (adj F) x := by
  have hzero (y : Mat I) (hy : y ∈ A) (hyfix : adj F y = y) :
      schwarzDefect (adj F) y y = 0 := by
    apply trace_faithful hrho (hF y hy)
    have htrace := trace_pair F rho (yᴴ * y)
    rw [hr, hrho.isHermitian.eq] at htrace
    simp only [hyfix, mul_sub, trace_sub, ← htrace, sub_self]
  have hstar := map_star_of_positive A (adj F) (schwarz_positive A (adj F) hF) x hx
  exact multiplies_of_defect A (adj F) hF hx (hzero x hx hfix)
    (hzero xᴴ (A.star_mem' hx) (by rw [hstar, hfix]))

-- Invariance of the fixed state space under one application of the modular operator.
private lemma fixed_modular_step (A : Alg I) (F : MatrixMap I I)
    (hmap : AlgebraExtension A A F) (hF : SchwarzOn A (adj F))
    {rho y : Mat I} (hrho : rho.PosDef) (hrA : rho ∈ A) (hr : F rho = rho)
    (hy : F y = y) : F (rho * y * supportPower rho (-1)) = rho * y * supportPower rho (-1) := by
  let x := y * supportPower rho (-1)
  have hx : x ∈ A := A.mul_mem (hy ▸ hmap.1 y) (supportPower_mem A hrA _)
  have hxr : x * rho = y := by
    rw [show x = y * supportPower rho (-1) from rfl, mul_assoc, supportPower_inv_mul rho hrho, mul_one]
  have hfix := fixed_of_weighted_fixed A F hF hrho hx hr (by rwa [hxr])
  have hcomm := fixed_multiplies A F hF hrho hr hx hfix
  have hd := (map_mul_of_adj_multiplies A A F hmap hF hx hcomm rho).2
  rw [hfix, hr] at hd
  simpa only [x, mul_assoc] using hd

private lemma pow_coordinates (rho : Mat I) (hr : rho.PosDef) (z : ℂ) :
    let U : Mat I := hr.isHermitian.eigenvectorUnitary
    cpow rho z = U * diagonal (fun i => Complex.exp (z * (Real.log (hr.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
  simp only [cpow, spectralFunction, dif_pos hr.isHermitian, (hr.eigenvalues_pos _).ne', if_false]

private lemma cpow_zero_of_posDef (rho : Mat I) (hr : rho.PosDef) : cpow rho 0 = 1 := by
  rw [pow_coordinates rho hr]
  simp only [zero_mul, Complex.exp_zero, diagonal_one, mul_one]
  exact Unitary.coe_mul_star_self hr.isHermitian.eigenvectorUnitary

private lemma conjugate_coordinates {U : Mat I} (hU : Uᴴ * U = 1) (f g : I → ℂ)
    (y : Mat I) (i j : I) :
    (Uᴴ * ((U * diagonal f * Uᴴ) * y * (U * diagonal g * Uᴴ)) * U) i j =
      (f i * g j) * (Uᴴ * y * U) i j := by
  have h : Uᴴ * ((U * diagonal f * Uᴴ) * y * (U * diagonal g * Uᴴ)) * U =
      diagonal f * (Uᴴ * y * U) * diagonal g := by
    calc
      _ = (Uᴴ * U) * (diagonal f * (Uᴴ * y * U) * diagonal g) * (Uᴴ * U) := by noncomm_ring
      _ = _ := by rw [hU, one_mul, mul_one]
  rw [h, mul_diagonal, diagonal_mul]
  ring

-- On the matrix entries in an eigenbasis of rho, one modular step multiplies
-- the (i,j) entry by the ratio of the corresponding eigenvalues.
private lemma step_coordinates (rho y : Mat I) (hr : rho.PosDef) (i j : I) :
    let U : Mat I := hr.isHermitian.eigenvectorUnitary
    (Uᴴ * (rho * y * supportPower rho (-1)) * U) i j =
      (((hr.isHermitian.eigenvalues i / hr.isHermitian.eigenvalues j : ℝ) : ℂ)) *
        (Uᴴ * y * U) i j := by
  let U : Mat I := hr.isHermitian.eigenvectorUnitary
  let e := hr.isHermitian.eigenvalues
  have hi : supportPower rho (-1) = U * diagonal (fun j => (((e j)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    rw [supportPower, hr.isHermitian.cfc_eq, IsHermitian.cfc]
    have hdiag : (Complex.ofReal ∘ (fun x : ℝ => if x = 0 then 0 else x ^ (-1 : ℝ)) ∘ e) =
        (fun j => (((e j)⁻¹ : ℝ) : ℂ)) := by
      funext j
      simp [e, (hr.eigenvalues_pos j).ne', Real.rpow_neg_one]
    exact congrArg (fun d : I → ℂ => U * Matrix.diagonal d * Uᴴ) hdiag
  have he : rho = U * diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    calc
      rho = Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hr.isHermitian.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ e)) := hr.isHermitian.spectral_theorem
      _ = _ := by rw [Unitary.conjStarAlgAut_apply]; rfl
  change (Uᴴ * (rho * y * supportPower rho (-1)) * U) i j = _
  rw [hi]
  refine (congrArg (fun X : Mat I => (Uᴴ * (X * y *
    (U * diagonal (fun j => (((e j)⁻¹ : ℝ) : ℂ)) * Uᴴ)) * U) i j) he).trans ?_
  rw [conjugate_coordinates (Unitary.coe_star_mul_self hr.isHermitian.eigenvectorUnitary)]
  simp only [e, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]

private lemma cpow_conjugate_fixed (A : Alg I) (F : MatrixMap I I)
    (hmap : AlgebraExtension A A F) (hF : SchwarzOn A (adj F))
    {rho y : Mat I} (hrho : rho.PosDef) (hrA : rho ∈ A) (hr : F rho = rho)
    (hy : F y = y) (z : ℂ) :
    F (cpow rho z * y * cpow rho (-z)) = cpow rho z * y * cpow rho (-z) := by
  classical
  let U : Mat I := hrho.isHermitian.eigenvectorUnitary
  let e := hrho.isHermitian.eigenvalues
  let node (ij : I × I) : ℂ := ↑(e ij.1 / e ij.2)
  let nodes := Finset.univ.image node
  let f (w : ℂ) := Complex.exp (z * (Real.log w.re : ℂ))
  let p := Lagrange.interpolate nodes id f
  have hp (i j : I) : p.eval (node (i, j)) = f (node (i, j)) :=
    Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => h)
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  let D (M : Mat I) := rho * M * supportPower rho (-1)
  let v (n : ℕ) := D^[n] y
  have hv (n : ℕ) : F (v n) = v n := by
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [show v (n + 1) = D (v n) from Function.iterate_succ_apply' D n y]
      exact fixed_modular_step A F hmap hF hrho hrA hr ih
  have hc (i j : I) (n : ℕ) : (Uᴴ * v n * U) i j = (node (i, j)) ^ n * (Uᴴ * y * U) i j := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [show v (n + 1) = D (v n) from Function.iterate_succ_apply' D n y]
      rw [show D (v n) = rho * v n * supportPower rho (-1) from rfl,
        step_coordinates rho (v n) hrho, ih, pow_succ']
      simp only [node, e, mul_assoc]
  let q := p.sum (fun n c => c • v n)
  have hq : q = cpow rho z * y * cpow rho (-z) := by
    have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hrho.isHermitian.eigenvectorUnitary
    suffices H : Uᴴ * q * U = Uᴴ * (cpow rho z * y * cpow rho (-z)) * U by
      have hcancel (X : Mat I) : U * (Uᴴ * X * U) * Uᴴ = X := by
        calc
          _ = (U * Uᴴ) * X * (U * Uᴴ) := by noncomm_ring
          _ = _ := by rw [hU, one_mul, mul_one]
      exact (hcancel _).symm.trans ((congrArg (fun X => U * X * Uᴴ) H).trans (hcancel _))
    ext i j
    have hpoly : (Uᴴ * q * U) i j = p.eval (node (i, j)) * (Uᴴ * y * U) i j := by
      rw [Polynomial.eval_eq_sum]
      simp only [q, Polynomial.sum, Matrix.mul_sum, Matrix.sum_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, hc, ← mul_assoc]
    rw [hpoly, hp, pow_coordinates rho hrho, pow_coordinates rho hrho,
      conjugate_coordinates (Unitary.coe_star_mul_self hrho.isHermitian.eigenvectorUnitary)]
    change Complex.exp (z * (Real.log ((↑(e i / e j) : ℂ).re) : ℂ)) * _ =
      (Complex.exp (z * ↑(Real.log (e i))) * Complex.exp ((-z) * ↑(Real.log (e j)))) * _
    rw [Complex.ofReal_re, Real.log_div (hrho.eigenvalues_pos i).ne' (hrho.eigenvalues_pos j).ne',
      Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add, neg_mul]
  rw [← hq]
  simp only [q, Polynomial.sum, map_sum, map_smul, hv]

/-- Reversibility is unchanged by modular saturation. -/
theorem solution [Nonempty I] [Nonempty J] (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (S : Set (Mat I)) (rho : Mat I) (h : Conditions A B T S rho) :
    FamilyReversible A B T S ↔ FamilyReversible A B T (saturation rho S) := by
  obtain ⟨hT, hS, hrS, hrho, _, hU, _⟩ := h
  constructor
  · rintro ⟨R, hR, hV, hRT⟩
    refine ⟨R, hR, hV, ?_⟩
    rintro _ ⟨sigma, hSigma, t, rfl⟩
    let F := R.comp T
    have hmap : AlgebraExtension A A F := by
      refine ⟨fun x => hR.1 (T x), ?_⟩
      intro x
      change adj F x ∈ A
      rw [adj_comp]
      exact hT.2 _
    have hF : SchwarzOn A (adj F) := by
      rw [adj_comp]
      exact schwarz_comp A B (adj R) (adj T) hR.2 hV.2 hU.2
    simpa only [neg_mul, F, LinearMap.comp_apply] using
      cpow_conjugate_fixed A F hmap hF hrho (hS rho hrS).1 (hRT rho hrS)
        (hRT sigma hSigma) (Complex.I * (t : ℂ))
  · rintro ⟨R, hR, hV, hRT⟩
    refine ⟨R, hR, hV, fun sigma hSigma => hRT sigma ?_⟩
    refine ⟨sigma, hSigma, 0, ?_⟩
    simp only [Complex.ofReal_zero, mul_zero, cpow_zero_of_posDef rho hrho,
      one_mul, mul_one]
