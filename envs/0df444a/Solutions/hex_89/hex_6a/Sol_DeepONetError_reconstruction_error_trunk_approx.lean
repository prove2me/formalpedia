-- Prove2me | solution 1 for DeepONetError.reconstruction_error_trunk_approx
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:20:32.627163+00:00
-- url     : https://prove2.me/submissions/f12ab8e7-49a9-4e98-ba3c-d3e091618cff

import Mathlib
import Definitions.hex_fb.hex_8e.Def_DeepONetError_Basic

open MeasureTheory

namespace DeepONetError

theorem _root_.solution {n p : ℕ} {U : Set (Fin n → ℝ)}
    [MeasurableSpace (L2 U)] [BorelSpace (L2 U)]
    (nu : Measure (L2 U)) (hnu : IsP2 nu)
    (lam : ℕ → ℝ) (phi : ℕ → L2 U) (hspec : IsSpectralDecomp (covOp nu) lam phi)
    (tau : Fin (p + 1) → L2 U) (htau : LinearIndependent ℝ (fun k : Fin p => tau k.succ)) :
    recErr nu (trunkRec tau) (optProj tau) ≤
      (1 + ∑' k, ENNReal.ofReal (lam k)) ^ ((1 : ℝ) / 2) *
          (⨆ k : Fin (p + 1), ‖optTrunk nu phi k - tau k‖ₑ) +
        (∑' k, ENNReal.ofReal (lam (k + p))) ^ ((1 : ℝ) / 2) := by
  classical
  let v : Fin p → L2 U := fun j => tau j.succ
  have h_mem_span : ∀ f : Fin p → ℝ, ∑ j, f j • v j ∈ Submodule.span ℝ (Set.range v) := by
    intro f
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have h_inner_sum : ∀ c : Fin p → ℝ,
      inner ℝ (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, c i * (gram v).mulVec c i := by
    intro c
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, mul_comm]
    rfl
  have h_inj : Function.Injective (gram v).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : inner ℝ (∑ i, c i • v i) (∑ j, c j • v j) = 0 := by
      rw [h_inner_sum c]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hci : (gram v).mulVec c i = 0 := congr_fun hc i
      rw [hci, mul_zero]
    rw [inner_self_eq_zero] at h0
    exact funext (Fintype.linearIndependent_iff.mp htau c h0)
  have h_surj : Function.Surjective (gram v).mulVecLin :=
    LinearMap.injective_iff_surjective.mp h_inj
  have hdet : IsUnit (gram v).det := by
    let N : Matrix (Fin p) (Fin p) ℝ := fun j k =>
      Classical.choose (h_surj (fun i => (1 : Matrix (Fin p) (Fin p) ℝ) i k)) j
    have hMN : gram v * N = 1 := by
      ext i k
      change (gram v).mulVecLin
        (Classical.choose (h_surj (fun i => (1 : Matrix (Fin p) (Fin p) ℝ) i k))) i = _
      exact congr_fun
        (Classical.choose_spec (h_surj (fun i => (1 : Matrix (Fin p) (Fin p) ℝ) i k))) i
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have h := congrArg Matrix.det hMN
    simpa [Matrix.det_mul, hzero] using h
  have h_biorth : ∀ k l : Fin p, inner ℝ (v l) (dualBasis v k) = if l = k then 1 else 0 := by
    intro k l
    rw [dualBasis, inner_sum]
    have h1 : (∑ j, inner ℝ (v l) ((gram v)⁻¹ k j • v j)) = ((gram v)⁻¹ * gram v) k l := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, real_inner_comm (v j) (v l)]
      rfl
    rw [h1, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
    by_cases h : l = k <;> simp [h, Ne.symm]
  have h_v_eq : ∀ l : Fin p, v l = ∑ m, gram v l m • dualBasis v m := by
    intro l
    simp only [dualBasis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin p, (∑ m, (gram v l m * (gram v)⁻¹ m j) • v j) =
        ((gram v * (gram v)⁻¹) l j) • v j := by
      intro j
      rw [← Finset.sum_smul, Matrix.mul_apply]
    simp_rw [h2, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h_orth_dual : ∀ (x : L2 U) (m : Fin p),
      inner ℝ (x - ∑ k, inner ℝ x (dualBasis v k) • v k) (dualBasis v m) = 0 := by
    intro x m
    rw [inner_sub_left, sum_inner]
    simp only [real_inner_smul_left, h_biorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have h_orth_v : ∀ (x : L2 U) (l : Fin p),
      inner ℝ (x - ∑ k, inner ℝ x (dualBasis v k) • v k) (v l) = 0 := by
    intro x l
    rw [h_v_eq l, inner_sum]
    exact Finset.sum_eq_zero fun m _ => by
      rw [real_inner_smul_right, h_orth_dual, mul_zero]
  have trace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (nu : Measure H) (hnu : IsP2 nu) (phi : ℕ → H)
      (hspec : IsSpectralDecomp (uncovOp nu) lam phi) :
      ∀ (W : Submodule ℝ H) [W.HasOrthogonalProjection],
        (∫⁻ v, ENNReal.ofReal (‖W.starProjection v‖ ^ 2) ∂nu) =
          ∑' k, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖W.starProjection (phi k)‖ ^ 2) := by
    have heig (i : ℕ) : uncovOp nu (phi i) = lam i • phi i := by
      have hs := (hspec.2.2 (phi i)).tsum_eq.symm
      rw [hs]
      simp [orthonormal_iff_ite.mp hspec.1, mul_ite, ite_smul]
    have hnorm : Integrable (fun v : H => ‖v‖ ^ 2) nu := by
      refine ⟨by fun_prop, ?_⟩
      simpa [hasFiniteIntegral_iff_enorm, enorm_pow] using hnu.2
    have henergy (i : ℕ) : (∫ v, (inner ℝ v (phi i)) ^ 2 ∂nu) = lam i := by
      have hint : Integrable (fun v : H => inner ℝ v (phi i) • v) nu := by
        apply hnorm.mono' (by fun_prop)
        filter_upwards with v
        rw [norm_smul, Real.norm_eq_abs, pow_two]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        simpa [hspec.1.norm_eq_one i] using abs_real_inner_le_norm v (phi i)
      calc
        _ = ∫ v, inner ℝ (phi i) (inner ℝ v (phi i) • v) ∂nu := by
          congr 1
          ext v
          rw [real_inner_smul_right, real_inner_comm (phi i) v, pow_two]
        _ = inner ℝ (phi i) (uncovOp nu (phi i)) := integral_inner hint _
        _ = lam i := by simp [heig, real_inner_smul_right, hspec.1.norm_eq_one]
    have hnonneg (i : ℕ) : 0 ≤ lam i := by
      rw [← henergy i]
      exact integral_nonneg fun v => sq_nonneg _
    have hcoeff (i : ℕ) : Integrable (fun v : H => (inner ℝ v (phi i)) ^ 2) nu := by
      apply hnorm.mono' (by fun_prop)
      filter_upwards with v
      have hle : |inner ℝ v (phi i)| ≤ ‖v‖ := by
        simpa [hspec.1.norm_eq_one] using abs_real_inner_le_norm v (phi i)
      simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hunit (x : H) (hx : ‖x‖ ≤ 1) :
        (∫⁻ v, ENNReal.ofReal (inner ℝ v x ^ 2) ∂nu) =
          ∑' k, ENNReal.ofReal (lam k) * ENNReal.ofReal (inner ℝ (phi k) x ^ 2) := by
      have hab (v : H) : |inner ℝ v x| ≤ ‖v‖ := by
        simpa using (abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg v))
      have hi : Integrable (fun v : H => inner ℝ v x • v) nu := by
        apply hnorm.mono' (by fun_prop)
        filter_upwards with v
        rw [norm_smul, Real.norm_eq_abs, pow_two]
        exact mul_le_mul_of_nonneg_right (hab v) (norm_nonneg _)
      have hi2 : Integrable (fun v : H => inner ℝ v x ^ 2) nu := by
        apply hnorm.mono' (by fun_prop)
        filter_upwards with v
        simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hab v) 2
      have hm : (∫ v, inner ℝ v x ^ 2 ∂nu) = inner ℝ x (uncovOp nu x) := by
        calc
          _ = ∫ v, inner ℝ x (inner ℝ v x • v) ∂nu := by
            congr 1
            ext v
            simp [real_inner_smul_right, real_inner_comm x v, pow_two]
          _ = _ := integral_inner hi x
      have hs : HasSum (fun k => lam k * inner ℝ (phi k) x ^ 2) (inner ℝ x (uncovOp nu x)) := by
        simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm x, pow_two, mul_assoc]
          using (innerSL ℝ x).hasSum (hspec.2.2 x)
      rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _), hm,
        ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnonneg k) (sq_nonneg _)) hs.summable]
      exact tsum_congr fun k => ENNReal.ofReal_mul (hnonneg k)
    obtain ⟨J, b, _⟩ := exists_hilbertBasis ℝ H
    haveI : Countable J := by
      apply Set.countable_univ_iff.mp
      have hd : (Set.univ : Set J).PairwiseDisjoint (fun j => Metric.ball (b j) (1/2)) := by
        intro i _ j _ hij
        apply Metric.ball_disjoint_ball
        have hh := norm_sub_sq_real (b i) (b j)
        rw [b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, b.orthonormal.2 hij] at hh
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (b i - b j)]
      exact hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
        (fun _ _ => Metric.nonempty_ball.mpr (by norm_num))
    have hparse (v : H) : (∑' j, ENNReal.ofReal (inner ℝ v (b j) ^ 2)) = ENNReal.ofReal (‖v‖ ^ 2) := by
      have hs : HasSum (fun j => inner ℝ v (b j) ^ 2) (‖v‖ ^ 2) := by
        simpa [pow_two, real_inner_comm (b _) v, real_inner_self_eq_norm_sq, sq] using b.hasSum_inner_mul_inner v v
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hs.summable, hs.tsum_eq]
    have hproject (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
        (∫⁻ v, ENNReal.ofReal (‖U.starProjection v‖ ^ 2) ∂nu) =
          ∑' k, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖U.starProjection (phi k)‖ ^ 2) := by
      simp_rw [← hparse, U.inner_starProjection_left_eq_right]
      rw [lintegral_tsum (fun j => by fun_prop)]
      have hu (j : J) : ‖U.starProjection (b j)‖ ≤ 1 :=
        (U.norm_starProjection_apply_le _).trans (b.orthonormal.norm_eq_one _).le
      simp_rw [hunit _ (hu _)]
      rw [ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
    exact hproject
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology (L2 U) := inferInstance
  letI : IsProbabilityMeasure nu := hnu.1
  let t := fun x : (L2 U) => x - mean nu
  let μ := nu.map t
  have ht : Measurable t := measurable_id.sub measurable_const
  have hid : MemLp (fun x : (L2 U) => x) 2 nu := by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
    refine ⟨by fun_prop, ?_⟩
    simpa [hasFiniteIntegral_iff_enorm, enorm_pow] using hnu.2
  have ht2 : MemLp t 2 nu := hid.sub (memLp_const _)
  have hμ : IsP2 μ := by
    refine ⟨Measure.isProbabilityMeasure_map ht.aemeasurable, ?_⟩
    rw [show μ = nu.map t from rfl, lintegral_map (by fun_prop) ht]
    simpa [hasFiniteIntegral_iff_enorm, enorm_pow] using
      (ht2.integrable_norm_pow' (p := 2)).hasFiniteIntegral
  have hcov : uncovOp μ = covOp nu := by
    funext w
    exact integral_map ht.aemeasurable (by fun_prop)
  have hzero : ∫ v, t v ∂nu = 0 := by
    dsimp [t]
    rw [integral_sub (hid.integrable (by norm_num)) (integrable_const _)]
    simp [mean]
  have hvar (f : (L2 U) → (L2 U)) (hf : MemLp f 2 nu) (hz : ∫ v, f v ∂nu = 0) (b : (L2 U)) :
      (∫ v, ‖b + f v‖ ^ 2 ∂nu) = ‖b‖ ^ 2 + ∫ v, ‖f v‖ ^ 2 ∂nu := by
    have hi := hf.integrable (by norm_num)
    have hj : Integrable (fun x => inner ℝ b (f x)) nu :=
      (innerSL ℝ b).integrable_comp hi
    simp_rw [norm_add_sq_real]
    have hk : Integrable (fun x => ‖b‖ ^ 2 + 2 * inner ℝ b (f x)) nu := (integrable_const _).add (hj.const_mul 2)
    rw [integral_add hk (hf.integrable_norm_pow' (p := 2)),
      integral_add (integrable_const (‖b‖ ^ 2)) (hj.const_mul 2), integral_const_mul, integral_inner hi, hz]
    simp
  have hE (f : (L2 U) → (L2 U)) (hf : MemLp f 2 nu) :
      (∫⁻ x, ‖f x‖ₑ ^ 2 ∂nu) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂nu) := by
    simpa [ENNReal.ofReal_pow (norm_nonneg _)] using
      (ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow' (p := 2))
        (ae_of_all _ fun x => sq_nonneg ‖f x‖)).symm
  let W := Submodule.span ℝ (Set.range v)
  haveI : Module.Finite ℝ W := Module.Finite.span_of_finite _ (Set.finite_range _)
  let Q := Wᗮ.starProjection
  let b := Q (mean nu - tau 0)
  have hres (u : L2 U) : u - trunkRec tau (optProj tau u) = b + Q (t u) := by
    let x := u - tau 0
    let y := ∑ k, inner ℝ x (dualBasis v k) • v k
    have hy : y ∈ W := h_mem_span _
    have he : y = W.starProjection x := by
      symm
      apply Submodule.eq_starProjection_of_mem_orthogonal hy
      apply (Submodule.mem_orthogonal _ _).mpr
      intro w hw
      have hin : W ≤ (ℝ ∙ (x - y))ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h_orth_v x k)
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hin hw)
    change u - (tau 0 + y) = Q (mean nu - tau 0) + Q (u - mean nu)
    rw [← map_add, show mean nu - tau 0 + (u - mean nu) = x by dsimp [x]; abel,
      he, show Q x = x - W.starProjection x by simp [Q, Submodule.starProjection_orthogonal]]
    dsimp only [x]
    abel
  have hf : MemLp (fun x => Q (t x)) 2 nu := Q.comp_memLp' ht2
  have hz : (∫ v, Q (t v) ∂nu) = 0 := by
    rw [Q.integral_comp_comm (ht2.integrable (by norm_num)), hzero, map_zero]
  let L (k : ℕ) := ENNReal.ofReal (lam k)
  let D := ⨆ j : Fin (p+1), ‖optTrunk nu phi j - tau j‖ₑ
  let F (k : ℕ) := L k * ‖Q (phi k)‖ₑ ^ 2
  have hid2 : (∫⁻ u, ‖trunkRec tau (optProj tau u) - u‖ₑ ^ 2 ∂nu) =
      ‖b‖ₑ ^ 2 + ∑' k, F k := by
    simp_rw [enorm_sub_rev (trunkRec tau _) _, hres]
    rw [hE (fun x => b + Q (t x)) ((memLp_const b).add hf), hvar _ hf hz,
      ENNReal.ofReal_add (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _),
      ← hE _ hf, ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1 <;> try simp only [ofReal_norm]
    have hh := trace μ hμ phi (hcov.symm ▸ hspec) Wᗮ
    rw [show μ = nu.map t from rfl, lintegral_map (by fun_prop) ht] at hh
    simpa [F,L,Q,ENNReal.ofReal_pow (norm_nonneg _)] using hh
  have hQ (x : L2 U) : ‖Q x‖ₑ ≤ ‖x‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (Wᗮ.norm_starProjection_apply_le x)
  have hb : ‖b‖ₑ ≤ D := (hQ _).trans
    (le_iSup (fun j : Fin (p+1) => ‖optTrunk nu phi j - tau j‖ₑ) 0)
  have hhead (k : ℕ) (hk : k ∈ Finset.range p) : F k ≤ L k * D^2 := by
    let j : Fin p := ⟨k, Finset.mem_range.mp hk⟩
    have hw : v j ∈ W := Submodule.subset_span (Set.mem_range_self j)
    have hq : Q (v j) = 0 := by
      simp [Q, Submodule.starProjection_orthogonal, W.starProjection_eq_self_iff.mpr hw]
    have he : Q (phi k) = Q (phi k - v j) := by rw [map_sub,hq,sub_zero]
    change L k * _ ≤ L k * _
    refine mul_le_mul_right (pow_le_pow_left' ?_ 2) _
    change ‖Q (phi k)‖ₑ ≤ D
    rw [he]
    exact (hQ _).trans (le_iSup (fun i : Fin (p+1) => ‖optTrunk nu phi i - tau i‖ₑ) j.succ)
  have htail (k : ℕ) : F k ≤ L k := by
    have hh : ‖Q (phi k)‖ₑ ≤ 1 := (hQ _).trans_eq (by simp [← ofReal_norm, hspec.1.norm_eq_one])
    exact (mul_le_mul_right (pow_le_pow_left' hh 2) (L k)).trans_eq (by simp)
  have hbound : ‖b‖ₑ ^ 2 + ∑' k, F k ≤
      (1 + ∑' k, L k) * D^2 + ∑' k, L (k+p) := by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := F) (k := p), ← add_assoc, add_mul, one_mul]
    apply add_le_add _ (ENNReal.tsum_le_tsum fun k => htail (k+p))
    apply add_le_add (pow_le_pow_left' hb 2)
    calc
      _ ≤ ∑ k ∈ Finset.range p, L k * D^2 := Finset.sum_le_sum hhead
      _ = (∑ k ∈ Finset.range p, L k) * D^2 := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_left (ENNReal.sum_le_tsum _) _
  unfold recErr
  rw [hid2]
  refine (ENNReal.rpow_le_rpow hbound (by norm_num : 0 ≤ (1:ℝ)/2)).trans ?_
  refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num <;> rfl

end DeepONetError
