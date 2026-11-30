-- Prove2me | solution 1 for DeepONetError.encoding_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:56:33.678282+00:00
-- url     : https://prove2.me/submissions/fd832d4e-d46a-49a2-a577-bca56a08b639

import Mathlib
import Definitions.hex_fb.hex_8e.Def_DeepONetError_Basic

open MeasureTheory

namespace DeepONetError

theorem _root_.solution {d m : ℕ} {Dset : Set (Fin d → ℝ)}
    [MeasurableSpace (L2 Dset)] [BorelSpace (L2 Dset)]
    (mu : Measure (L2 Dset)) (hmu : IsP2 mu) (hmean : mean mu = 0)
    (lam : ℕ → ℝ) (phi : ℕ → L2 Dset) (hspec : IsSpectralDecomp (covOp mu) lam phi)
    (E : L2 Dset → EuclideanSpace ℝ (Fin m)) (Dec : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] L2 Dset) :
    (∑' k, ENNReal.ofReal (lam (k + m))) ≤ (∫⁻ u, ‖Dec (E u) - u‖ₑ ^ 2 ∂mu) ∧
      (∑' k, ENNReal.ofReal (lam (k + m))) ^ ((1 : ℝ) / 2) ≤ encErr mu E Dec := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (L2 Dset) := inferInstance
  have hdist (u : L2 Dset) :
      Metric.infEDist u (Dec.range : Set (L2 Dset)) ≤ ‖Dec (E u) - u‖ₑ := by
    rw [← edist_eq_enorm_sub, edist_comm]
    exact Metric.infEDist_le_edist_of_mem ⟨E u, rfl⟩
  have hgeom : projErr mu (Dec.range : Set (L2 Dset)) ≤
      ∫⁻ u, ‖Dec (E u) - u‖ₑ ^ 2 ∂mu :=
    lintegral_mono fun u => pow_le_pow_left' (hdist u) 2
  have hd : Module.finrank ℝ Dec.range ≤ m := by
    simpa using LinearMap.finrank_range_le Dec
  have hcenter : covOp mu = uncovOp mu := by
    funext w
    simp [covOp, uncovOp, hmean]
  rw [hcenter] at hspec
  have linear {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (nu : Measure H) (hnu : IsP2 nu) (phi : ℕ → H)
      (hspec : IsSpectralDecomp (uncovOp nu) lam phi) :
      let V := Submodule.span ℝ (Set.range fun i : Fin m => phi i)
      projErr nu (V : Set H) = (∑' k, ENNReal.ofReal (lam (k+m))) ∧
      ∀ (W : Submodule ℝ H) [Module.Finite ℝ W], Module.finrank ℝ W ≤ m →
        projErr nu (V : Set H) ≤ projErr nu (W : Set H) := by
    have heig (i : ℕ) : uncovOp nu (phi i) = lam i • phi i := by
      have hs := (hspec.2.2 (phi i)).tsum_eq.symm
      rw [hs]
      simp [orthonormal_iff_ite.mp hspec.1, mul_ite, ite_smul]
    let V := Submodule.span ℝ (Set.range (fun i : Fin m => phi i))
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
    have hsum (s : Finset ℕ) : ∑ k ∈ s, lam k ≤ ∫ v, ‖v‖ ^ 2 ∂nu := by
      simp_rw [← henergy]
      rw [← integral_finsetSum s (fun i _ => hcoeff i)]
      apply integral_mono (integrable_finsetSum _ (fun i _ => hcoeff i)) hnorm
      intro v
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm v] using
        (hspec.1.sum_inner_products_le (s := s) v)
    have hlamSummable : Summable lam := summable_of_sum_le hnonneg hsum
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
    have : Countable J := by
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
    have herr (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
        projErr nu (U : Set H) = ∑' k, ENNReal.ofReal (lam k) *
          ENNReal.ofReal (‖Uᗮ.starProjection (phi k)‖ ^ 2) := by
      rw [← hproject]
      apply lintegral_congr
      intro v
      have hd : Metric.infDist v (U : Set H) = ‖v - U.starProjection v‖ := by
        simp only [Metric.infDist_eq_iInf, dist_eq_norm, Submodule.starProjection_minimal]
        rfl
      have hf := Metric.infEDist_ne_top (x := v) (show (U : Set H).Nonempty from ⟨0, U.zero_mem⟩)
      rw [← ENNReal.ofReal_toReal hf, ← Metric.infDist, hd, ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp [Submodule.starProjection_orthogonal]
    have : Module.Finite ℝ V := Module.Finite.span_of_finite _ (Set.finite_range _)
    have hfirst (k : ℕ) (hk : k < m) : phi k ∈ V :=
      Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
    have hlast (k : ℕ) (hk : m ≤ k) : phi k ∈ Vᗮ := by
      have hle : V ≤ (ℝ ∙ phi k)ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        exact hspec.1.2 (by omega : k ≠ i.val)
      exact (Submodule.mem_orthogonal _ _).mpr fun x hx =>
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hx))
    have htail : projErr nu (V : Set H) = ∑' k, ENNReal.ofReal (lam (k+m)) := by
      let f (k : ℕ) := ENNReal.ofReal (lam k) * ENNReal.ofReal (‖Vᗮ.starProjection (phi k)‖ ^ 2)
      rw [herr V]
      change ∑' k, f k = _
      refine (Summable.sum_add_tsum_nat_add' (f := f) (k := m) ENNReal.summable).symm.trans ?_
      have hz (i : ℕ) (hi : i ∈ Finset.range m) : Vᗮ.starProjection (phi i) = 0 := by
        simp [Submodule.starProjection_orthogonal, V.starProjection_eq_self_iff.mpr (hfirst i (Finset.mem_range.mp hi))]
      rw [Finset.sum_eq_zero (fun i hi => by dsimp only [f]; rw [hz i hi]; simp), zero_add]
      apply tsum_congr
      intro k
      dsimp only [f]
      rw [Vᗮ.starProjection_eq_self_iff.mpr (hlast (k+m) (by omega)), hspec.1.norm_eq_one]
      simp
    have hbudget (U : Submodule ℝ H) [Module.Finite ℝ U] (s : Finset ℕ) :
        ∑ k ∈ s, ‖U.starProjection (phi k)‖ ^ 2 ≤ Module.finrank ℝ U := by
      let e := stdOrthonormalBasis ℝ U
      have hrow (k : ℕ) : ‖U.starProjection (phi k)‖ ^ 2 =
          ∑ i, inner ℝ (phi k) (e i : H) ^ 2 := by
        change ‖U.orthogonalProjectionOnto (phi k)‖ ^ 2 = _
        rw [← e.sum_sq_inner_right]
        exact Finset.sum_congr rfl fun i _ => by
          rw [U.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
      simp_rw [hrow]
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin (Module.finrank ℝ U), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖(e i : H)‖ = 1 := e.orthonormal.norm_eq_one i
          simpa [Real.norm_eq_abs, sq_abs, hi] using hspec.1.sum_inner_products_le (s := s) (e i : H)
        _ = _ := by simp
    have hbest (U : Submodule ℝ H) [Module.Finite ℝ U] (hd : Module.finrank ℝ U ≤ m) :
        projErr nu (V : Set H) ≤ projErr nu (U : Set H) := by
      let a (k : ℕ) := ‖U.starProjection (phi k)‖ ^ 2
      let r (k : ℕ) := ‖Uᗮ.starProjection (phi k)‖ ^ 2
      let c := lam (m-1)
      have ha (k : ℕ) : 0 ≤ a k := sq_nonneg _
      have hr (k : ℕ) : 0 ≤ r k := sq_nonneg _
      have har (k : ℕ) : a k + r k = 1 := by
        simpa [a,r,hspec.1.norm_eq_one] using (U.norm_sq_eq_add_norm_sq_starProjection (phi k)).symm
      have hbound (s : Finset ℕ) : ∑ k ∈ s, a k ≤ m := (hbudget U s).trans (by exact_mod_cast hd)
      have sa := summable_of_sum_le ha hbound
      have sb : Summable (fun k => lam k * r k) := hlamSummable.of_nonneg_of_le
        (fun k => mul_nonneg (hnonneg k) (hr k)) (fun k => by simpa using mul_le_mul_of_nonneg_left (show r k ≤ 1 by linarith [har k, ha k]) (hnonneg k))
      have sata := (summable_nat_add_iff m).2 sa
      have slta := (summable_nat_add_iff m).2 hlamSummable
      have srta := (summable_nat_add_iff m).2 sb
      have hb : ∑' k, a (k+m) ≤ ∑ k ∈ Finset.range m, r k := by
        have ht := sa.tsum_le_of_sum_le hbound
        rw [← sa.sum_add_tsum_nat_add m] at ht
        have hsumar : (∑ k ∈ Finset.range m, a k) + ∑ k ∈ Finset.range m, r k = m := by
          rw [← Finset.sum_add_distrib]
          simp [har]
        linarith
      have hhead : c * ∑ k ∈ Finset.range m, r k ≤ ∑ k ∈ Finset.range m, lam k * r k := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (hspec.2.1 (by have := Finset.mem_range.mp hk; omega)) (hr k)
      have htcomp : ∑' k, lam (k+m) ≤ (∑' k, lam (k+m) * r (k+m)) + c * ∑' k, a (k+m) := by
        rw [← sata.tsum_mul_left, ← srta.tsum_add (sata.mul_left c)]
        apply slta.tsum_le_tsum _ (srta.add (sata.mul_left c))
        intro k
        have hl : lam (k+m) ≤ c := hspec.2.1 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hl) (ha (k+m)),
          congrArg (fun z : ℝ => lam (k+m) * z) (har (k+m))]
      have hreal : ∑' k, lam (k+m) ≤ ∑' k, lam k * r k := by
        rw [← sb.sum_add_tsum_nat_add m]
        linarith [mul_le_mul_of_nonneg_left hb (hnonneg (m-1))]
      rw [htail, herr U]
      convert ENNReal.ofReal_le_ofReal hreal using 1 <;>
        simp only [ENNReal.ofReal_tsum_of_nonneg (fun k => hnonneg (k+m)) slta,
          ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnonneg k) (hr k)) sb,
          ENNReal.ofReal_mul (hnonneg _), r]
    exact ⟨htail, fun W _ => hbest W⟩
  obtain ⟨htail, hbest⟩ := linear mu hmu phi hspec
  have hle : (∑' k, ENNReal.ofReal (lam (k + m))) ≤ (∫⁻ u, ‖Dec (E u) - u‖ₑ ^ 2 ∂mu) :=
    htail.symm.le.trans ((hbest Dec.range hd).trans hgeom)
  exact ⟨hle, ENNReal.rpow_le_rpow hle (by positivity)⟩

end DeepONetError
