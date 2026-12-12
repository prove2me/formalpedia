-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P35.corollary_3_20
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:37:33.568797+00:00
-- url     : https://prove2.me/submissions/19fc989d-032c-4274-a058-6b04aa33065e

import Definitions.hex_28.hex_bd.Def_QAlgorithms_Papers_Independent_Intakenext100_P35

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open QAlgorithms.Papers.Independent.Intakenext100.P35

namespace InverseGeneratorGrowth

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A normalized positive-real Laplace resolvent is power bounded by the original
semigroup bound. The product identities connect it to the bounded inverse. -/
private theorem normalized_resolvent (A : DenseClosedGraphOperator X)
    (T : C0SemigroupData X) (hT : Generates T A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ s : ℝ, 0 ≤ s → ‖T.val s‖ ≤ M)
    (R : X →L[ℂ] X) (hR : InverseAt A 0 R) (a : ℝ) (ha : 0 < a) :
    ∃ S : X →L[ℂ] X, (∀ n : ℕ, ‖S ^ n‖ ≤ M) ∧
      (1 - S) * (1 + (a : ℂ) • R) = 1 ∧
      (1 + (a : ℂ) • R) * (1 - S) = 1 := by
  let f (x : X) (s : ℝ) : X := Real.exp (-a * s) • T.val s x
  let U (x : X) : X := ∫ s in Ioi (0 : ℝ), f x s
  have Tzero : T.val 0 = 1 := T.property.1.1
  have Tadd (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) :
      T.val (s + t) = T.val s * T.val t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [Tzero]
    · exact T.property.1.2.1 s t hs ht
  have hcont (x : X) : ContinuousOn (f x) (Ici 0) :=
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-a * s)).continuousOn.smul
      (T.property.2 x)
  have hweight : IntegrableOn (fun s : ℝ => Real.exp (-a * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) _
  have hweight_integral : (∫ s in Ioi (0 : ℝ), Real.exp (-a * s)) = a⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
    simp [one_div]
  have hnorm (x : X) : ∀ s ∈ Ioi (0 : ℝ), ‖f x s‖ ≤ Real.exp (-a * s) * (M * ‖x‖) := by
    intro s hs
    dsimp only [f]
    rw [norm_smul_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact (T.val s).le_of_opNorm_le (hbound s hs.le) x
  have hf (x : X) : IntegrableOn (f x) (Ioi 0) :=
    (hweight.mul_const _).mono' ((hcont x |>.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (hnorm x)))
  have hU (x : X) : ‖U x‖ ≤ (a⁻¹ * M) * ‖x‖ := by
    calc
      ‖U x‖ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * (M * ‖x‖) :=
        norm_integral_le_of_norm_le (hweight.mul_const _)
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (hnorm x)))
      _ = _ := by rw [integral_mul_const, hweight_integral, mul_assoc]
  let L : X →ₗ[ℂ] X :=
    { toFun := U
      map_add' := fun x y => by
        simp only [U, f, map_add, smul_add]
        exact integral_add (hf x) (hf y)
      map_smul' := fun c x => by
        simp only [U, f, map_smul, RingHom.id_apply, smul_comm (Real.exp (-a * _)) c]
        exact integral_smul c _ }
  let B : X →L[ℂ] X := L.mkContinuous _ hU
  let S : X →L[ℂ] X := (a : ℂ) • B
  have S_apply (x : X) : S x = a • U x := rfl
  have hshift (x : X) (v : ℝ) (hv : 0 < v) :
      T.val v (U x) = Real.exp (a * v) • (U x - ∫ s in 0..v, f x s) := by
    have hpre : (fun s : ℝ => s + v) ⁻¹' Ioi v = Ioi 0 := by
      ext s
      simp
    have htranslate : (∫ s in Ioi (0 : ℝ), f x (s + v)) = ∫ s in Ioi v, f x s := by
      rw [← hpre]
      exact (measurePreserving_add_right volume v).setIntegral_preimage_emb
        (MeasurableEquiv.addRight v).measurableEmbedding (f x) _
    dsimp only [U]
    rw [← (T.val v).integral_comp_comm (hf x), ← intervalIntegral.integral_Ioi_sub_Ioi (hf x) hv.le,
      sub_sub_cancel, ← htranslate, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only [f]
    rw [ContinuousLinearMap.map_smul_of_tower, smul_smul, ← Real.exp_add]
    rw [show a * v + -a * (s + v) = -a * s by ring]
    rw [add_comm s v, Tadd v s hv hs.le, mul_apply_eq_comp]
  have hgraph (x : X) : (U x, x - (a : ℂ) • U x) ∈ A.graph := by
    apply (hT _ _).2
    have hzero : f x 0 = x := by simp [f, Tzero]
    have hd : HasDerivWithinAt (fun v => ∫ s in 0..v, f x s) x (Ici 0) 0 := by
      have hh := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
        (a := 0) (by simp : IntervalIntegrable (f x) volume 0 0)
        (((hcont x).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0)
        ((hcont x 0 (self_mem_Ici : (0 : ℝ) ∈ Ici 0)).mono Ioi_subset_Ici_self)
      rwa [hzero] at hh
    have he : HasDerivAt (fun v => Real.exp (a * v)) a 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).exp)
    have hd' : HasDerivWithinAt (fun v => Real.exp (a * v) • (U x - ∫ s in 0..v, f x s))
        (a • U x - x) (Ici 0) 0 := by
      convert he.hasDerivWithinAt.smul ((hasDerivWithinAt_const 0 (Ici 0) (U x)).sub hd) using 1
      · rfl
      · change a • U x - x = Real.exp (a * 0) • (0 - x) + a • (U x - ∫ s in 0..0, f x s)
        simp [sub_eq_add_neg, add_comm]
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd'
    rw [neg_sub]
    apply hd'.congr'
    filter_upwards [eventually_mem_nhdsWithin] with v hv
    rw [slope_def_module, sub_zero, ← Complex.ofReal_inv, hshift x v hv]
    simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_same, sub_zero, one_smul]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) v⁻¹ _
  have hright : (1 + (a : ℂ) • R) * (1 - S) = 1 := by
    ext x
    have hx : R (x - S x) = U x := by simpa [S_apply, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] using hR.2 _ _ (hgraph x)
    change x - S x + (a : ℂ) • R (x - S x) = x
    rw [hx]
    simp [S_apply]
  have TR (v : ℝ) (hv : 0 < v) (x : X) : R (T.val v x) = T.val v (R x) := by
    suffices hg : (T.val v (R x), T.val v x) ∈ A.graph by
      simpa using hR.2 _ _ hg
    apply (hT _ _).2
    have hbase := (hT (R x) x).1 (by simpa using hR.1 x)
    have hlim := ((T.val v).continuous.tendsto (-x)).comp hbase
    simp only [map_neg, Function.comp_def, map_smul, map_sub] at hlim
    apply hlim.congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have ht : T.val v (T.val s (R x)) = T.val s (T.val v (R x)) := by
      exact DFunLike.congr_fun ((Tadd v s hv hs.le).symm.trans
        ((congrArg T.val (add_comm v s)).trans (Tadd s v hs hv.le))) (R x)
    rw [ht]
  have hcomm : Commute R B := by
    ext x
    change R (U x) = U (R x)
    dsimp only [U]
    rw [← R.integral_comp_comm (hf x)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only [f]
    rw [ContinuousLinearMap.map_smul_of_tower, TR s hs]
  have hleft : (1 - S) * (1 + (a : ℂ) • R) = 1 := by
    have hRS : Commute R S := hcomm.smul_right (a : ℂ)
    have h : Commute (1 + (a : ℂ) • R) (1 - S) :=
      (Commute.one_left (1 - S)).add_left
        (((Commute.one_right R).sub_right hRS).smul_left (a : ℂ))
    rw [← h.eq, hright]
  refine ⟨S, ?_, hleft, hright⟩
  have hpowers (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : X) : ‖(S ^ n) (T.val t x)‖ ≤ M * ‖x‖ := by
    induction n generalizing t with
    | zero => simpa using (T.val t).le_of_opNorm_le (hbound t ht) x
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, S_apply, ContinuousLinearMap.map_smul_of_tower,
        norm_smul_of_nonneg ha.le]
      dsimp only [U]
      rw [← (S ^ n).integral_comp_comm (hf _)]
      calc
        a * ‖∫ s in Ioi (0 : ℝ), (S ^ n) (f (T.val t x) s)‖ ≤
            a * ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * (M * ‖x‖) := by
          gcongr a * ?_
          apply norm_integral_le_of_norm_le (hweight.mul_const _)
          apply (ae_restrict_iff' measurableSet_Ioi).2
          filter_upwards with s hs
          dsimp only [f]
          rw [ContinuousLinearMap.map_smul_of_tower, norm_smul_of_nonneg (Real.exp_pos _).le]
          have ht' : T.val s (T.val t x) = T.val (s + t) x :=
            DFunLike.congr_fun (Tadd s t hs ht).symm x
          rw [ht']
          gcongr
          exact ih (s + t) (add_nonneg hs.le ht)
        _ = M * ‖x‖ := by rw [integral_mul_const, hweight_integral, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  intro n
  apply (S ^ n).opNorm_le_bound hM
  simpa [Tzero] using hpowers n 0 le_rfl

section Circle

open AddCircle Finset
open scoped InnerProductSpace

local notation "𝕌" => UnitAddCircle
local notation "μ" => (haarAddCircle (T := 1))
local notation "χ" => (fourier (T := 1))

private theorem integral_chi (n : ℤ) : (∫ w : 𝕌, χ n w ∂μ) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst n
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hn zero_lt_one)

private theorem circle_integrable {E : Type*} [NormedAddCommGroup E] {f : 𝕌 → E}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private theorem inner_fourier_sum (N : ℕ) (j : ℕ → ℤ) (a : ℕ → Y) (b : ℕ → Y) (w : 𝕌) :
    @inner ℂ Y _ (∑ i ∈ range N, χ (j i) w • a i) (∑ k ∈ range N, χ (j k) w • b k) =
      ∑ i ∈ range N, ∑ k ∈ range N, χ (j k - j i) w * @inner ℂ Y _ (a i) (b k) := by
  simp only [sum_inner]
  refine sum_congr rfl fun i hi => ?_
  simp only [inner_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [inner_smul_left, inner_smul_right, ← fourier_neg, sub_eq_add_neg, fourier_add]
  ring

private theorem fourier_sum_square (N : ℕ) (j : ℕ → ℤ) (hj : Function.Injective j) (a : ℕ → Y) :
    (∫ w : 𝕌, ‖∑ i ∈ range N, χ (j i) w • a i‖ ^ 2 ∂μ) = ∑ i ∈ range N, ‖a i‖ ^ 2 := by
  have hc (i k : ℕ) : Continuous (fun w : 𝕌 => χ (j k - j i) w * @inner ℂ Y _ (a i) (a k)) := by
    fun_prop
  have hinner :
      (∫ w : 𝕌, @inner ℂ Y _ (∑ i ∈ range N, χ (j i) w • a i)
        (∑ k ∈ range N, χ (j k) w • a k) ∂μ) = ∑ i ∈ range N, @inner ℂ Y _ (a i) (a i) := by
    simp_rw [inner_fourier_sum]
    rw [integral_finsetSum _ (fun i _ => circle_integrable (continuous_finsetSum _ (fun k _ => hc i k)))]
    refine sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ (fun k _ => circle_integrable (hc i k))]
    simp_rw [integral_mul_const, integral_chi, sub_eq_zero, hj.eq_iff, ite_mul, one_mul, zero_mul]
    simp [hi, eq_comm]
  have hint : Integrable (fun w : 𝕌 => @inner ℂ Y _ (∑ i ∈ range N, χ (j i) w • a i)
        (∑ k ∈ range N, χ (j k) w • a k)) μ := by
    apply circle_integrable
    simp_rw [inner_fourier_sum]
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun k _ => hc i k))
  have h := (integral_re hint).trans (congrArg Complex.re hinner)
  simpa only [← RCLike.re_to_complex, ← InnerProductSpace.norm_sq_eq_re_inner, map_sum] using h

/-- Coefficient extraction against two finite orbit sums on the unit circle. -/
private theorem integral_orbit_pair (N : ℕ) (c : ℕ → ℂ) (a b : ℕ → Y) :
    (∫ w : 𝕌, (∑ k ∈ range N, c k * χ k w) *
      @inner ℂ Y _ (∑ j ∈ range N, χ j w • a j) (∑ i ∈ range N, χ (-(i : ℤ)) w • b i) ∂μ) =
    ∑ k ∈ range N, ∑ ji ∈ HasAntidiagonal.antidiagonal k, c k * @inner ℂ Y _ (a ji.1) (b ji.2) := by
  have hexpand (w : 𝕌) : @inner ℂ Y _ (∑ j ∈ range N, χ j w • a j)
      (∑ i ∈ range N, χ (-(i : ℤ)) w • b i) =
      ∑ j ∈ range N, ∑ i ∈ range N, χ (-(i : ℤ) - j) w * @inner ℂ Y _ (a j) (b i) := by
    simp only [sum_inner]
    refine sum_congr rfl fun j hj => ?_
    simp only [inner_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, inner_smul_right, ← fourier_neg, sub_eq_add_neg, fourier_add]
    ring
  have hterm (k j i : ℕ) : Continuous (fun w : 𝕌 => χ ((k : ℤ) + (-(i : ℤ) - j)) w *
      (c k * @inner ℂ Y _ (a j) (b i))) := by fun_prop
  have hcombine (w : 𝕌) (k j i : ℕ) : (c k * χ k w) *
      (χ (-(i : ℤ) - j) w * @inner ℂ Y _ (a j) (b i)) =
      χ ((k : ℤ) + (-(i : ℤ) - j)) w * (c k * @inner ℂ Y _ (a j) (b i)) := by
    rw [fourier_add]
    ring
  simp_rw [hexpand, Finset.sum_mul, Finset.mul_sum, hcombine]
  rw [integral_finsetSum _ (fun k _ => circle_integrable (continuous_finsetSum _
    (fun j _ => continuous_finsetSum _ (fun i _ => hterm k j i))))]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ (fun j _ => circle_integrable (continuous_finsetSum _ (fun i _ => hterm k j i)))]
  simp_rw [integral_finsetSum _ (fun i _ => circle_integrable (hterm k _ i)), integral_mul_const,
    integral_chi, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_product', ← Finset.sum_filter]
  apply sum_congr _ (by simp)
  ext ⟨j, i⟩
  rw [mem_filter, mem_product, HasAntidiagonal.mem_antidiagonal, Finset.mem_range, Finset.mem_range]
  have hkn := Finset.mem_range.mp hk
  omega

/-- Coefficients of the scalar series for `(1-z)⁻¹ᐟ²`. -/
private def halfWeight (n : ℕ) : ℝ := (-1 : ℝ) ^ n * Ring.choose (-(1 / 2 : ℝ)) n

private theorem halfWeight_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * halfWeight (n + 1) = ((n : ℝ) + 1 / 2) * halfWeight n := by
  have hchoose (x : ℝ) : ((n : ℝ) + 1) * Ring.choose x (n + 1) =
      (x - n) * Ring.choose x n := by
    apply (mul_right_cancel₀ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n))
    have h₁ := Ring.descPochhammer_eq_factorial_smul_choose x (n + 1)
    have h₂ := Ring.descPochhammer_eq_factorial_smul_choose x n
    rw [descPochhammer_succ_right] at h₁
    simp only [nsmul_eq_mul, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h₁ h₂
    rw [h₂] at h₁
    linear_combination -h₁
  have h := hchoose (-(1 / 2 : ℝ))
  simp only [halfWeight, pow_succ]
  linear_combination -((-1 : ℝ) ^ n) * h

private theorem halfWeight_square (n : ℕ) : halfWeight n ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [halfWeight]
  | succ n ih =>
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hrec : halfWeight (n + 1) = (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) * halfWeight n := by
      rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm (halfWeight (n + 1)), halfWeight_recurrence]
    have hratio : ((n : ℝ) + 1 / 2) ^ 2 * ((n : ℝ) + 2) ≤ ((n : ℝ) + 1) ^ 3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, hrec, mul_pow]
    calc
      _ ≤ (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ 1 / ((n : ℝ) + 1 + 1) := by
        rw [div_pow, div_mul_div_comm, mul_one, ← pow_succ, add_assoc]
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hratio

private theorem halfWeight_convolution (k : ℕ) :
    (∑ ij ∈ HasAntidiagonal.antidiagonal k, halfWeight ij.1 * halfWeight ij.2) = 1 := by
  have hh := Ring.add_choose_eq (R := ℝ) (r := -(1 / 2)) (s := -(1 / 2)) k (Commute.refl _)
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num] at hh
  calc
    _ = (-1 : ℝ) ^ k * Ring.choose (-1 : ℝ) k := by
      rw [hh, Finset.mul_sum]
      apply sum_congr rfl
      intro ij hij
      unfold halfWeight
      rw [← HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
      ring
    _ = 1 := by
      rw [Ring.choose_neg', Ring.multichoose_one, Units.smul_def, zsmul_eq_mul,
        Int.cast_negOnePow_natCast, mul_one, ← pow_add, ← two_mul, pow_mul]
      norm_num

private theorem halfWeight_energy (N : ℕ) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1) :
    ∑ i ∈ range N, (halfWeight i * r ^ i) ^ 2 ≤ 4 * (-Real.log (1 - r)) := by
  have hrpos : 0 < r := by linarith
  have hrs : r ^ 2 < 1 := by nlinarith
  have hsr := Real.hasSum_pow_div_log_of_abs_lt_one (x := r ^ 2) (by rwa [abs_of_nonneg (sq_nonneg r)])
  have hs_le : ∑ i ∈ range N, (r ^ 2) ^ (i + 1) / ((i : ℝ) + 1) ≤ -Real.log (1 - r ^ 2) :=
    hsr.tsum_eq ▸ hsr.summable.sum_le_tsum _ (fun i _ => by positivity)
  have hlog : -Real.log (1 - r ^ 2) ≤ -Real.log (1 - r) := by
    apply neg_le_neg
    apply Real.log_le_log (by linarith)
    nlinarith
  have hlogpos : 0 ≤ -Real.log (1 - r) := by
    simpa using Real.log_le_log (show 0 < 1 - r by linarith) (show 1 - r ≤ 1 by linarith)
  have hscale : 1 ≤ 4 * r ^ 2 := by nlinarith
  apply (mul_le_mul_iff_left₀ (show 0 < r ^ 2 by positivity)).1
  calc
    (∑ i ∈ range N, (halfWeight i * r ^ i) ^ 2) * r ^ 2 ≤
        ∑ i ∈ range N, (r ^ 2) ^ (i + 1) / ((i : ℝ) + 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = halfWeight i ^ 2 * ((r ^ 2) ^ i * r ^ 2) := by
          rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
          ring
        _ ≤ (1 / ((i : ℝ) + 1)) * ((r ^ 2) ^ i * r ^ 2) :=
          mul_le_mul_of_nonneg_right (halfWeight_square i) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    _ ≤ -Real.log (1 - r) := hs_le.trans hlog
    _ ≤ (4 * (-Real.log (1 - r))) * r ^ 2 := by
      calc
        _ = (-Real.log (1 - r)) * 1 := by ring
        _ ≤ (-Real.log (1 - r)) * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hscale hlogpos
        _ = _ := by ring

/-- The polynomial calculus of a radially damped power-bounded Hilbert-space
operator has logarithmic norm in the disk sup norm. -/
private theorem polynomial_bound [CompleteSpace Y]
    (S : Y →L[ℂ] Y) (M : ℝ) (hS : ∀ n : ℕ, ‖S ^ n‖ ≤ M)
    (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1) (p : Polynomial ℂ) :
    ‖Polynomial.aeval ((r : ℂ) • S) p‖ ≤
      (4 * M ^ 2 * (-Real.log (1 - r))) * ‖Polynomial.aeval (χ 1) p‖ := by
  let K := ‖Polynomial.aeval (χ 1) p‖
  let E := 4 * (-Real.log (1 - r))
  have hE : 0 ≤ E := by
    have h := Real.log_le_log (show 0 < 1 - r by linarith) (show 1 - r ≤ 1 by linarith)
    rw [Real.log_one] at h
    dsimp [E]
    linarith
  have hK : 0 ≤ K := norm_nonneg _
  change _ ≤ (4 * M ^ 2 * (-Real.log (1 - r))) * K
  rw [show 4 * M ^ 2 * (-Real.log (1 - r)) = M ^ 2 * E by unfold E; ring]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg (mul_nonneg (sq_nonneg M) hE) hK)
  intro y x hy hx
  let N := p.natDegree + 1
  let d (i : ℕ) : ℝ := halfWeight i * r ^ i
  let a (i : ℕ) : Y := (d i : ℂ) • (S ^ i).adjoint x
  let b (i : ℕ) : Y := (d i : ℂ) • (S ^ i) y
  let f (w : 𝕌) : Y := ∑ j ∈ range N, χ j w • a j
  let g (w : 𝕌) : Y := ∑ i ∈ range N, χ (-(i : ℤ)) w • b i
  let P : C(𝕌, ℂ) := Polynomial.aeval (χ 1) p
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hPa (w : 𝕌) : P w = ∑ k ∈ range N, p.coeff k * χ k w := by
    have hpow (k : ℕ) : χ 1 w ^ k = χ k w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← fourier_add, Nat.cast_succ]
    change (ContinuousMap.evalAlgHom ℂ ℂ w) (Polynomial.aeval (χ 1) p) = _
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    apply sum_congr rfl
    intro k hk
    rw [map_smul, map_pow]
    change p.coeff k * χ 1 w ^ k = _
    rw [hpow]
  have horbits : (∫ w : 𝕌, P w * @inner ℂ Y _ (f w) (g w) ∂μ) =
      @inner ℂ Y _ x (Polynomial.aeval ((r : ℂ) • S) p y) := by
    simp only [hPa, f, g]
    rw [integral_orbit_pair, Polynomial.aeval_eq_sum_range]
    simp only [_root_.sum_apply, inner_sum, smul_apply, inner_smul_right, smul_pow]
    refine sum_congr rfl fun k hk => ?_
    simp only [a, b, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, ← pow_add]
    have hcoeff : (∑ ji ∈ HasAntidiagonal.antidiagonal k,
        (d ji.1 : ℂ) * (d ji.2 : ℂ)) = (r : ℂ) ^ k := by
      rw [← Complex.ofReal_pow]
      suffices (∑ ji ∈ HasAntidiagonal.antidiagonal k, d ji.1 * d ji.2) = r ^ k by
        simpa only [Complex.ofReal_mul, Complex.ofReal_sum] using congrArg Complex.ofReal this
      calc
        _ = (∑ ji ∈ HasAntidiagonal.antidiagonal k, halfWeight ji.1 * halfWeight ji.2) * r ^ k := by
          rw [Finset.sum_mul]
          refine sum_congr rfl fun ji hji => ?_
          rw [← HasAntidiagonal.mem_antidiagonal.mp hji, pow_add]
          unfold d
          ring
        _ = _ := by rw [halfWeight_convolution, one_mul]
    calc
      _ = (∑ ji ∈ HasAntidiagonal.antidiagonal k, (d ji.1 : ℂ) * (d ji.2 : ℂ)) *
          (p.coeff k * @inner ℂ Y _ x ((S ^ k) y)) := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun ji hji => ?_
        rw [HasAntidiagonal.mem_antidiagonal.mp hji]
        ring
      _ = _ := by rw [hcoeff]; ring
  have henergy (v : ℕ → Y) (j : ℕ → ℤ) (hj : Function.Injective j)
      (hb : ∀ i, ‖v i‖ ≤ |d i| * M) :
      (∫ w : 𝕌, ‖∑ i ∈ range N, χ (j i) w • v i‖ ^ 2 ∂μ) ≤ M ^ 2 * E := by
    rw [fourier_sum_square N j hj]
    calc
      _ ≤ ∑ i ∈ range N, (|d i| * M) ^ 2 :=
        sum_le_sum fun i _ => by gcongr; exact hb i
      _ = M ^ 2 * (∑ i ∈ range N, d i ^ 2) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_pow, sq_abs, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (halfWeight_energy N r hr hr') (sq_nonneg _)
  have ha_bound (i : ℕ) : ‖a i‖ ≤ |d i| * M := by
    dsimp only [a]
    rw [norm_smul, Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [hx] using (ContinuousLinearMap.adjoint (S ^ i)).le_of_opNorm_le
      (by simpa using hS i) x
  have hb_bound (i : ℕ) : ‖b i‖ ≤ |d i| * M := by
    dsimp only [b]
    rw [norm_smul, Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [hy] using (S ^ i).le_of_opNorm_le (hS i) y
  have hpf := henergy a (fun i => (i : ℤ)) Int.ofNat_injective ha_bound
  have hpg := henergy b (fun i => -(i : ℤ)) (neg_injective.comp Int.ofNat_injective) hb_bound
  have hR : (∫ w : 𝕌, ‖f w‖ * ‖g w‖ ∂μ) ≤ M ^ 2 * E := by
    have holder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f) : MemLp f 2 μ))
      (by simpa using (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g) : MemLp g 2 μ))
    have holder' : (∫ w : 𝕌, ‖f w‖ * ‖g w‖ ∂μ) ≤
        Real.sqrt (∫ w : 𝕌, ‖f w‖ ^ 2 ∂μ) * Real.sqrt (∫ w : 𝕌, ‖g w‖ ^ 2 ∂μ) := by
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using holder
    calc
      _ ≤ _ := holder'
      _ ≤ Real.sqrt (M ^ 2 * E) * Real.sqrt (M ^ 2 * E) :=
        mul_le_mul (Real.sqrt_le_sqrt hpf) (Real.sqrt_le_sqrt hpg) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (mul_nonneg (sq_nonneg _) hE)
  have hint : Integrable (fun w : 𝕌 => K * (‖f w‖ * ‖g w‖)) μ :=
    circle_integrable (by fun_prop)
  calc
    _ ≤ ‖@inner ℂ Y _ (Polynomial.aeval ((r : ℂ) • S) p y) x‖ := Complex.re_le_norm _
    _ = ‖@inner ℂ Y _ x (Polynomial.aeval ((r : ℂ) • S) p y)‖ := norm_inner_symm _ _
    _ = ‖∫ w : 𝕌, P w * @inner ℂ Y _ (f w) (g w) ∂μ‖ := by rw [horbits]
    _ ≤ ∫ w : 𝕌, K * (‖f w‖ * ‖g w‖) ∂μ := by
      apply norm_integral_le_of_norm_le hint
      filter_upwards with w
      rw [norm_mul]
      exact mul_le_mul (P.norm_coe_le_norm w) (norm_inner_le_norm _ _) (norm_nonneg _) hK
    _ ≤ K * (M ^ 2 * E) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hR hK
    _ = _ := by ring

private theorem scalar_exp_bound (z : ℂ) (hz : ‖z‖ < 1) :
    ‖NormedSpace.exp (1 - (1 - z)⁻¹)‖ ≤ Real.exp (1 / 2) := by
  have hne : 1 - z ≠ 0 := by
    intro h
    have heq : z = 1 := (sub_eq_zero.mp h).symm
    simp [heq] at hz
  have hpos := Complex.normSq_pos.mpr hne
  have hquad : Complex.normSq (1 - z) ≤ 2 * (1 - z).re := by
    have h : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h ⊢
    nlinarith
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [Complex.sub_re, Complex.one_re, Complex.inv_re]
  have := (le_div_iff₀ hpos).2 (by linarith : (1 / 2 : ℝ) * Complex.normSq (1 - z) ≤ (1 - z).re)
  linarith

/-- Pass to the exponential inside the closure of the polynomials in a single pair.
The two coordinates record operator evaluation and scalar evaluation together. -/
private theorem radial_exp_bound [CompleteSpace Y]
    (S : Y →L[ℂ] Y) (M : ℝ) (hM : 0 ≤ M) (hS : ∀ n : ℕ, ‖S ^ n‖ ≤ M)
    (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1) :
    let V := ∑' n : ℕ, (((r ^ 2 : ℝ) : ℂ) • S) ^ n
    ‖NormedSpace.exp (1 - V)‖ ≤ (4 * M ^ 2 * (-Real.log (1 - r))) * Real.exp (1 / 2) := by
  dsimp only
  let X₀ : C(𝕌, ℂ) := χ 1
  let Z₁ : Y →L[ℂ] Y := ((r ^ 2 : ℝ) : ℂ) • S
  let Z₂ : C(𝕌, ℂ) := (r : ℂ) • X₀
  let Z : (Y →L[ℂ] Y) × C(𝕌, ℂ) := (Z₁, Z₂)
  let _ : NormedAlgebra ℚ (Y →L[ℂ] Y) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ C(𝕌, ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let V := ∑' n : ℕ, Z ^ n
  let K := 4 * M ^ 2 * (-Real.log (1 - r))
  let D := (Algebra.adjoin ℂ {Z}).topologicalClosure
  have r_nonneg : 0 ≤ r := by linarith
  have hZ (n : ℕ) : ‖Z ^ n‖ ≤ max M 1 * r ^ n := by
    change max ‖Z₁ ^ n‖ ‖Z₂ ^ n‖ ≤ _
    apply max_le
    · dsimp only [Z₁]
      rw [smul_pow, norm_smul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        ← pow_mul, mul_comm 2 n, pow_mul]
      have hp : r ^ n ≤ 1 := pow_le_one₀ r_nonneg hr'.le
      calc
        _ ≤ (r ^ n) ^ 2 * M := mul_le_mul_of_nonneg_left (hS n) (sq_nonneg _)
        _ ≤ (r ^ n) * max M 1 := by
          rw [pow_two]
          calc
            (r ^ n * r ^ n) * M ≤ (r ^ n * 1) * M := by gcongr
            _ ≤ _ := by rw [mul_one]; gcongr; exact le_max_left _ _
        _ = _ := mul_comm _ _
    · have hn : ‖Z₂‖ = r := by
        dsimp only [Z₂, X₀]
        rw [norm_smul, fourier_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r_nonneg]
      calc
        _ ≤ ‖Z₂‖ ^ n := norm_pow_le _ _
        _ ≤ _ := by rw [hn]; exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  have hsum : Summable (fun n : ℕ => Z ^ n) :=
    ((summable_geometric_of_lt_one r_nonneg hr').mul_left (max M 1)).of_norm_bounded hZ
  have hZ_mem : Z ∈ D := (Algebra.adjoin ℂ {Z}).le_topologicalClosure (Algebra.self_mem_adjoin_singleton ℂ Z)
  have hV_mem : V ∈ D := tsum_mem (Algebra.adjoin ℂ {Z}).isClosed_topologicalClosure
    (fun n => pow_mem hZ_mem n)
  let F := NormedSpace.exp (1 - V)
  have hF_mem : F ∈ D := NormedSpace.exp_mem (R := ℂ)
    (Algebra.adjoin ℂ {Z}).isClosed_topologicalClosure (sub_mem (one_mem D) hV_mem)
  have hD : (D : Set ((Y →L[ℂ] Y) × C(𝕌, ℂ))) ⊆ {P | ‖P.1‖ ≤ K * ‖P.2‖} := by
    dsimp only [D]
    rw [Subalgebra.topologicalClosure_coe]
    refine closure_minimal ?_ (isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm))
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    rintro _ ⟨p, rfl⟩
    let q : Polynomial ℂ := p.comp (Polynomial.C (r : ℂ) * Polynomial.X)
    change ‖(Polynomial.aeval Z p).1‖ ≤ K * ‖(Polynomial.aeval Z p).2‖
    rw [Polynomial.aeval_prod_apply]
    change ‖Polynomial.aeval Z₁ p‖ ≤ K * ‖Polynomial.aeval Z₂ p‖
    have hq₁ : Polynomial.aeval ((r : ℂ) • S) q = Polynomial.aeval Z₁ p := by
      rw [Polynomial.aeval_comp]
      congr 1
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_smul, Z₁, pow_two, Complex.ofReal_mul]
    have hq₂ : Polynomial.aeval X₀ q = Polynomial.aeval Z₂ p := by
      rw [Polynomial.aeval_comp]
      congr 1
      simp [Z₂, Algebra.algebraMap_eq_smul_one]
    rw [← hq₁, ← hq₂]
    exact polynomial_bound S M hS r hr hr' q
  have hV₁ : V.1 = ∑' n : ℕ, Z₁ ^ n := by
    let L := ContinuousLinearMap.fst ℂ (Y →L[ℂ] Y) C(𝕌, ℂ)
    have hmap : HasSum (fun n : ℕ => Z₁ ^ n) V.1 := by
      convert hsum.hasSum.map L L.continuous using 1
      · funext n
        exact (map_pow (RingHom.fst (Y →L[ℂ] Y) C(𝕌, ℂ)) Z n).symm
      · rfl
    exact hmap.tsum_eq.symm
  have hF₂ (w : 𝕌) : ‖F.2 w‖ ≤ Real.exp (1 / 2) := by
    have hzw : ‖Z₂ w‖ < 1 := by
      change ‖(r : ℂ) * χ 1 w‖ < 1
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r_nonneg,
        fourier_apply, Circle.norm_coe, mul_one]
    have hv : V.2 w = (1 - Z₂ w)⁻¹ := by
      let L := (ContinuousMap.evalCLM ℂ w).comp (ContinuousLinearMap.snd ℂ (Y →L[ℂ] Y) C(𝕌, ℂ))
      have hmap : HasSum (fun n : ℕ => (Z₂ w) ^ n) (V.2 w) := by
        convert hsum.hasSum.map L L.continuous using 1
        · ext n
          change (Z₂ ^ n) w = _
          exact (map_pow (ContinuousMap.evalAlgHom ℂ ℂ w) Z₂ n)
        · rfl
      exact hmap.unique (hasSum_geometric_of_norm_lt_one hzw)
    have hexp : F.2 w = NormedSpace.exp (1 - (1 - Z₂ w)⁻¹) := by
      change (NormedSpace.exp (1 - V)).2 w = _
      rw [Prod.snd_exp]
      change (NormedSpace.exp (1 - V.2)) w = _
      have h := NormedSpace.map_exp ((ContinuousMap.evalAlgHom ℂ ℂ w).toRingHom)
          (ContinuousMap.evalCLM ℂ w).continuous (1 - V.2)
      change (NormedSpace.exp (1 - V.2)) w = NormedSpace.exp ((1 - V.2) w) at h
      rw [h]
      simp [hv]
    rw [hexp]
    exact scalar_exp_bound (Z₂ w) hzw
  have hnorm₂ := (ContinuousMap.norm_le F.2 (Real.exp_pos _).le).mpr hF₂
  have hK : 0 ≤ K := by
    have hlog := Real.log_le_log (show 0 < 1 - r by linarith) (show 1 - r ≤ 1 by linarith)
    simp only [Real.log_one] at hlog
    exact mul_nonneg (by positivity) (neg_nonneg.mpr hlog)
  have hnorm₁ : ‖F.1‖ ≤ K * Real.exp (1 / 2) := (hD hF_mem).trans (mul_le_mul_of_nonneg_left hnorm₂ hK)
  simpa only [F, Prod.fst_exp, Prod.fst_sub, Prod.fst_one, hV₁, K, Z₁] using hnorm₁

end Circle

section Perturbation

variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private theorem norm_exp_endomorphism (Q : Y →L[ℂ] Y) :
    ‖NormedSpace.exp Q‖ ≤ Real.exp ‖Q‖ := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  have hseries := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖Q‖
  rw [← Real.exp_eq_exp_ℝ] at hseries
  apply tsum_of_norm_bounded hseries
  intro n
  rw [norm_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  change (n.factorial : ℝ)⁻¹ * ‖Q ^ n‖ ≤ (n.factorial : ℝ)⁻¹ * ‖Q‖ ^ n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases n.eq_zero_or_pos with rfl | hn
  · change ‖ContinuousLinearMap.id ℂ Y‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' _ hn

/-- The bounded inverse controls the perturbation from `S` to `r²S`.
Choosing `1-r` proportional to `t⁻²` keeps the exponential error bounded. -/
private theorem inverse_exp_bound
    (R S : Y →L[ℂ] Y) (M : ℝ) (hM : 0 ≤ M) (hS : ∀ n : ℕ, ‖S ^ n‖ ≤ M)
    (t : ℝ) (ht : 2 * (1 + ‖R‖) ≤ t)
    (hleft : (1 - S) * (1 + (t : ℂ) • R) = 1)
    (hright : (1 + (t : ℂ) • R) * (1 - S) = 1) :
    ‖NormedSpace.exp ((-(t : ℂ)) • R)‖ ≤
      (16 * M ^ 2 * (Real.exp (1 / 2) * Real.exp 1)) * Real.log t := by
  let _ : NormedAlgebra ℚ (Y →L[ℂ] Y) := NormedAlgebra.restrictScalars ℚ ℂ _
  let D := 1 + ‖R‖
  let v := D * t
  have hD : 1 ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have ht₂ : 2 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hv : 2 ≤ v := by
    calc
      2 ≤ t := ht₂
      _ ≤ D * t := le_mul_of_one_le_left htpos.le hD
  let δ := ((2 * v) ^ 2)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by positivity)
  have hδ : δ ≤ 1 / 2 := by
    unfold δ
    apply (inv_le_comm₀ (by positivity) (by norm_num)).2
    norm_num
    nlinarith
  let r := 1 - δ
  have hr : 1 / 2 ≤ r := by unfold r; linarith
  have hr' : r < 1 := sub_lt_self _ hδpos
  let q := r ^ 2
  let ε := 1 - q
  have hq0 : 0 ≤ q := sq_nonneg r
  have hq1 : q < 1 := by unfold q; nlinarith
  have hε0 : 0 ≤ ε := sub_nonneg.mpr hq1.le
  have hε : ε ≤ 1 / (2 * v ^ 2) := by
    have he : ε ≤ 2 * δ := by dsimp [ε, q, r]; nlinarith [sq_nonneg δ]
    refine he.trans (le_of_eq ?_)
    unfold δ
    field_simp
  let B : Y →L[ℂ] Y := (t : ℂ) • R
  let U : Y →L[ℂ] Y := 1 + B
  let W : Y →L[ℂ] Y := (q : ℂ) • S
  let V : Y →L[ℂ] Y := ∑' n : ℕ, W ^ n
  have hB : ‖B‖ ≤ v := by
    unfold B v D
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
    nlinarith
  have hU : ‖U‖ ≤ v := by
    unfold U
    have hone : ‖(1 : Y →L[ℂ] Y)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    apply (norm_add_le _ _).trans
    have hB' : ‖B‖ = t * ‖R‖ := by
      unfold B
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
    rw [hB']
    unfold v D
    nlinarith
  have hs : Summable (fun n : ℕ => W ^ n) := by
    apply ((summable_geometric_of_lt_one hq0 hq1).mul_left M).of_norm_bounded
    intro n
    unfold W
    rw [smul_pow, norm_smul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hS n) (pow_nonneg hq0 n)).trans_eq (mul_comm _ _)
  have hV_left : V * (1 - W) = 1 := hs.tsum_pow_mul_one_sub
  have hcomm : Commute U S := by
    change U * S = S * U
    change (1 - S) * U = 1 at hleft
    change U * (1 - S) = 1 at hright
    rw [sub_mul, one_mul] at hleft
    rw [mul_sub, mul_one] at hright
    exact sub_right_inj.mp (hright.trans hleft.symm)
  have hVU : Commute U V := Commute.tsum_right _ (fun n => (hcomm.smul_right _).pow_right n)
  have hprod : (1 - W) * U = 1 + (ε : ℂ) • B := by
    change (1 - S) * U = 1 at hleft
    have hSU : S * U = B := by
      rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hleft
      rw [show U = 1 + B from rfl] at hleft
      exact add_left_cancel hleft.symm
    change (1 - (q : ℂ) • S) * U = _
    rw [sub_mul, one_mul, smul_mul_assoc, hSU]
    change (1 + B) - (q : ℂ) • B = _
    rw [add_sub_assoc]
    congr 1
    have he : (ε : ℂ) = 1 - (q : ℂ) := by simp [ε]
    rw [he, sub_smul, one_smul]
  have hud : U = V + (ε : ℂ) • (V * B) := by
    calc
      U = V * ((1 - W) * U) := by rw [← mul_assoc, hV_left, one_mul]
      _ = _ := by rw [hprod, mul_add, mul_one, mul_smul_comm]
  have hεv : ε * v ≤ 1 / 2 := by
    have h₁ : ε * (2 * v ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε
    have h₂ : ε * v ≤ ε * v * v := by
      exact le_mul_of_one_le_right (mul_nonneg hε0 (by linarith)) (by linarith)
    nlinarith
  have hV : ‖V‖ ≤ 2 * v := by
    have h := norm_sub_le U ((ε : ℂ) • (V * B))
    rw [hud, add_sub_cancel_right] at h
    rw [← hud] at h
    have hterm : ‖(ε : ℂ) • (V * B)‖ ≤ ‖V‖ * (1 / 2) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0]
      calc
        _ ≤ ε * (‖V‖ * ‖B‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) hε0
        _ ≤ ε * (‖V‖ * v) := by gcongr
        _ = ‖V‖ * (ε * v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hεv (norm_nonneg _)
    linarith
  have herror : ‖V - U‖ ≤ 1 := by
    rw [norm_sub_rev V U, hud, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0]
    calc
      _ ≤ ε * (‖V‖ * ‖B‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) hε0
      _ ≤ ε * ((2 * v) * v) := by gcongr
      _ = ε * (2 * v ^ 2) := by ring
      _ ≤ 1 := (le_div_iff₀ (by positivity)).mp hε
  have hlog : -Real.log (1 - r) ≤ 4 * Real.log t := by
    have heta : 0 < 2 * D := by positivity
    have hb := Real.log_le_log heta ht
    rw [show 1 - r = δ by unfold r; ring, show δ = ((2 * D * t) ^ 2)⁻¹ by unfold δ v; ring_nf,
      Real.log_inv, neg_neg, Real.log_pow, Real.log_mul heta.ne' htpos.ne']
    norm_num
    linarith
  have hF := radial_exp_bound S M hM hS r hr hr'
  change ‖NormedSpace.exp (1 - V)‖ ≤ (4 * M ^ 2 * (-Real.log (1 - r))) * Real.exp (1 / 2) at hF
  have hF' : ‖NormedSpace.exp (1 - V)‖ ≤ (16 * M ^ 2 * Real.exp (1 / 2)) * Real.log t := by
    refine hF.trans ?_
    calc
      _ ≤ (4 * M ^ 2 * (4 * Real.log t)) * Real.exp (1 / 2) := by gcongr
      _ = _ := by ring
  have hc : Commute (1 - V) (V - U) :=
    (Commute.one_left _).sub_left ((Commute.refl V).sub_right hVU.symm)
  have hsplit : (-(t : ℂ)) • R = (1 - V) + (V - U) := by
    change (-(t : ℂ)) • R = (1 - V) + (V - (1 + B))
    rw [neg_smul]
    change -B = _
    abel
  rw [hsplit, NormedSpace.exp_add_of_commute hc]
  calc
    _ ≤ ‖NormedSpace.exp (1 - V)‖ * ‖NormedSpace.exp (V - U)‖ := norm_mul_le _ _
    _ ≤ ((16 * M ^ 2 * Real.exp (1 / 2)) * Real.log t) * Real.exp 1 := by
      apply mul_le_mul hF' ((norm_exp_endomorphism _).trans (Real.exp_le_exp.mpr herror))
        (norm_nonneg _) ((norm_nonneg _).trans hF')
    _ = _ := by ring

end Perturbation

end InverseGeneratorGrowth

universe u

theorem solution {X : Type u} [NormedAddCommGroup X] [ns : NormedSpace ℂ X] [CompleteSpace X]
    (A : DenseClosedGraphOperator X) (hA : HilbertGenerator A)
    (R : X →L[ℂ] X) (hR : InverseAt A 0 R) :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧ ∀ t : ℝ, T ≤ t →
      ‖NormedSpace.exp ((-(t : ℂ)) • R)‖ ≤ C * Real.log t := by
  obtain ⟨⟨ip, hip⟩, T, hT⟩ := hA
  change ip.toNormedSpace = ns at hip
  subst ns
  let _ : InnerProductSpace ℂ X := ip
  obtain ⟨M₀, hM₀, hbound₀⟩ := T.property.1.2.2.1
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (s : ℝ) (hs : 0 ≤ s) : ‖T.val s‖ ≤ M := (hbound₀ s hs).trans (le_max_left _ _)
  refine ⟨16 * M ^ 2 * (Real.exp (1 / 2) * Real.exp 1), 2 * (1 + ‖R‖), by positivity,
    by linarith [norm_nonneg R], fun t ht => ?_⟩
  have htpos : 0 < t := by linarith [norm_nonneg R]
  obtain ⟨S, hS, hleft, hright⟩ := InverseGeneratorGrowth.normalized_resolvent A T hT M hM.le hbound R hR t htpos
  exact InverseGeneratorGrowth.inverse_exp_bound R S M hM.le hS t ht hleft hright
