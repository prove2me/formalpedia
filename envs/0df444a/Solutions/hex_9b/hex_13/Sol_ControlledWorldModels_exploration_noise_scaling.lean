-- Prove2me | solution 1 for ControlledWorldModels.exploration_noise_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:12:06.572962+00:00
-- url     : https://prove2.me/submissions/b56865a0-b969-40a3-9050-d8b772e9d6db

import Mathlib
import Definitions.hex_d2.hex_4c.Def_ControlledWorldModels_Basic

open MeasureTheory ProbabilityTheory

namespace ControlledWorldModels

theorem _root_.solution {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin d) ℝ) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ν : Measure (Fin d → ℝ)) (htr : IsStationaryTransition A B (policyLaw K σ) ν)
    (Fc : Set ((Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ))
    (hFc : IsRichPredictorClass A B (policyLaw K σ) ν Fc)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (hcls : ∀ D : Matrix (Fin d) (Fin m) ℝ,
      (fun y a => trueMean A B (Q : Matrix (Fin d) (Fin d) ℝ) y a +
        D.mulVec (a - condMeanAct (policyLaw K σ)
          ((Q : Matrix (Fin d) (Fin d) ℝ).transpose.mulVec y))) ∈ Fc) :
    condActCov (policyLaw K σ) = σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) ∧
    transMargin (policyLaw K σ) = σ ^ 2 ∧
    (0 < σ → ∀ δ : ℝ, 0 < δ → ∃ F ∈ Fc, Continuous (Function.uncurry F) ∧
      onPolicyExcess A B (policyLaw K σ) ν (Q : Matrix (Fin d) (Fin d) ℝ) F = ENNReal.ofReal δ ∧
      cfError A B (policyLaw K σ) (Q : Matrix (Fin d) (Fin d) ℝ) F = ENNReal.ofReal (δ / σ ^ 2)) ∧
    (σ = 0 → ∃ F ∈ Fc, Continuous (Function.uncurry F) ∧
      onPolicyExcess A B (policyLaw K σ) ν (Q : Matrix (Fin d) (Fin d) ℝ) F = 0 ∧
      cfError A B (policyLaw K σ) (Q : Matrix (Fin d) (Fin d) ℝ) F = 1) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have coord {n : ℕ} (i : Fin n) : MemLp (fun z : Fin n → ℝ => z i) 2 (stdGauss n) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  have gram {n : ℕ} (i j : Fin n) : ∫ z, z i * z j ∂(stdGauss n) = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      simpa only [stdGauss, if_true, pow_two] using
        (integral_comp_eval (i := i) (μ := fun _ : Fin n => gaussianReal 0 1)
          (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
    · have ind : iIndepFun (fun (k : Fin n) (z : Fin n → ℝ) => z k) (stdGauss n) :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
      simp [eq, stdGauss, integral_eval]
  let P := (stdGauss d).prod (stdGauss m)
  let c := Real.sqrt (1 - σ^2)
  let T := fun p : (Fin d → ℝ) × (Fin m → ℝ) => (p.1, c • K.mulVec p.1 + σ • p.2)
  have prob (n : ℕ) : IsProbabilityMeasure (stdGauss n) := by unfold stdGauss; infer_instance
  letI := prob d
  letI := prob m
  have mt : Continuous T := by dsimp [T]; fun_prop
  have mp : MeasurePreserving T P (policyLaw K σ) := ⟨mt.measurable, rfl⟩
  have lin (i : Fin m) : MemLp (fun z => K.mulVec z i) 2 (stdGauss d) := by
    simp_rw [Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum _ fun j _ => (coord j).const_mul _
  have kmom (i : Fin m) (j : Fin d) : ∫ z, K.mulVec z i * z j ∂(stdGauss d) = K i j := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum (f := fun k (z : Fin d → ℝ) => K i k * (z k * z j)) _ fun k _ =>
      ((coord k).integrable_mul (coord j)).const_mul _]
    simp [integral_const_mul, gram, mul_ite]
  have mean {n : ℕ} (i : Fin n) : ∫ z, z i ∂(stdGauss n) = 0 := by
    simp [stdGauss, integral_eval]
  have cross (i : Fin m) (j : Fin d) :
      ∫ w, w.2 i * w.1 j ∂(policyLaw K σ) = c * K i j := by
    unfold policyLaw
    rw [integral_map mt.measurable.aemeasurable (by fun_prop)]
    change (∫ p, (c * K.mulVec p.1 i + σ * p.2 i) * p.1 j ∂P) = _
    simp_rw [add_mul, mul_assoc]
    have h₁ := (((lin i).integrable_mul (coord j)).comp_fst (ν := stdGauss m)).const_mul c
    have h₂ := (((coord i).comp_measurePreserving (measurePreserving_snd (μ := stdGauss d) (ν := stdGauss m))).integrable_mul
      ((coord j).comp_measurePreserving (measurePreserving_fst (μ := stdGauss d) (ν := stdGauss m)))).const_mul σ
    rw [integral_add (f := fun p : (Fin d → ℝ) × (Fin m → ℝ) => c * (K.mulVec p.1 i * p.1 j)) (g := fun p : (Fin d → ℝ) × (Fin m → ℝ) => σ * (p.2 i * p.1 j)) h₁ h₂, integral_const_mul, integral_const_mul]
    have mix : ∫ p : (Fin d → ℝ) × (Fin m → ℝ), p.2 i * p.1 j ∂P = 0 := by
      simp_rw [mul_comm]
      rw [integral_prod_mul (fun z : Fin d → ℝ => z j) (fun z : Fin m → ℝ => z i), mean, zero_mul]
    rw [mix, integral_fun_fst (fun z => K.mulVec z i * z j), kmom]
    simp
  have regression (z : Fin d → ℝ) : condMeanAct (policyLaw K σ) z = c • K.mulVec z := by
    ext i
    simp [condMeanAct, Matrix.mulVec_apply_eq_sum, cross, Finset.mul_sum, mul_assoc]
  let μ := policyLaw K σ
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (μ := P) mt.measurable.aemeasurable
  have mapμ : P.map T = μ := rfl
  have regμ : ∀ z, condMeanAct μ z = c • K.mulVec z := regression
  have hsle : (MeasurableSpace.comap (Prod.fst : (Fin d → ℝ) × (Fin m → ℝ) → _) inferInstance) ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have cond (i : Fin m) :
      (fun w : (Fin d → ℝ) × (Fin m → ℝ) => c * K.mulVec w.1 i) =ᵐ[μ]
        condExp (MeasurableSpace.comap (Prod.fst : (Fin d → ℝ) × (Fin m → ℝ) → _) inferInstance) μ (fun w => w.2 i) := by
    have l := (((lin i).integrable (by norm_num)).const_mul c).comp_fst (stdGauss m)
    have n := (((coord i).integrable (by norm_num)).const_mul σ).comp_snd (stdGauss d)
    have a : Integrable (fun w => w.2 i) μ := (mp.integrable_comp (by fun_prop)).mp (l.add n)
    have b : Integrable (fun w => c * K.mulVec w.1 i) μ := (mp.integrable_comp (by fun_prop)).mp l
    apply ae_eq_condExp_of_forall_setIntegral_eq hsle a (fun _ _ _ => b.integrableOn)
    · rintro _ ⟨s, hs, rfl⟩ _
      rw [← mapμ, setIntegral_map (measurable_fst hs) (by fun_prop) mt.measurable.aemeasurable,
        setIntegral_map (measurable_fst hs) (by fun_prop) mt.measurable.aemeasurable]
      have e : T ⁻¹' (Prod.fst ⁻¹' s) = s ×ˢ Set.univ := by ext; simp [T]
      rw [e]
      change (∫ p in s ×ˢ Set.univ, c * K.mulVec p.1 i ∂P) =
        ∫ p in s ×ˢ Set.univ, c * K.mulVec p.1 i + σ * p.2 i ∂P
      rw [integral_add l.integrableOn n.integrableOn]
      have ez : ∫ p in s ×ˢ Set.univ, σ * p.2 i ∂P = 0 := by
        rw [setIntegral_prod _ n.integrableOn]
        simp [integral_const_mul, mean]
      rw [ez, add_zero]
    · have h : Measurable (fun z : Fin d → ℝ => c * K.mulVec z i) := by fun_prop
      exact (h.comp (Measurable.of_comap_le (le_refl (MeasurableSpace.comap (Prod.fst : (Fin d → ℝ) × (Fin m → ℝ) → _) inferInstance)))).aestronglyMeasurable
  have cov : condActCov μ = σ^2 • 1 := by
    ext i j
    unfold condActCov
    calc
      _ = ∫ w, (w.2 i - c * K.mulVec w.1 i) * (w.2 j - c * K.mulVec w.1 j) ∂μ := by
        apply integral_congr_ae
        filter_upwards [cond i, cond j] with w hi hj
        rw [← hi, ← hj]
      _ = ∫ p, σ^2 * (p.2 i * p.2 j) ∂P := by
        rw [← mapμ, integral_map mt.measurable.aemeasurable (by fun_prop)]
        apply integral_congr_ae
        exact .of_forall fun p => by dsimp [T]; ring
      _ = _ := by
        rw [integral_const_mul, integral_fun_snd (fun z : Fin m → ℝ => z i * z j), gram]
        simp [Matrix.one_apply]
  have hray (v : Fin m → ℝ) :
      (∑ i, v i * (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec v i) = σ^2 * sqNorm v := by
    simp [Matrix.smul_mulVec, sqNorm, Finset.mul_sum, pow_two, mul_left_comm, mul_assoc, mul_comm]
  have hmargin (hcov : condActCov (policyLaw K σ) = σ ^ 2 • 1) :
      transMargin (policyLaw K σ) = σ^2 := by
    unfold transMargin lamMin
    rw [hcov]
    have himg : ((fun x : Fin m → ℝ => ∑ i, x i * (σ^2 • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec x i) ''
        {x | sqNorm x = 1}) = {σ^2} := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        change sqNorm x = 1 at hx
        simp [hray, hx]
      · rintro (rfl : t = σ^2)
        let x : Fin m → ℝ := Pi.single 0 1
        have hx : sqNorm x = 1 := by classical simp [sqNorm, x, Pi.single_apply]
        exact ⟨x, hx, by simp [hray, hx]⟩
    rw [himg, csInf_singleton]
  have hrot (z : Fin d → ℝ) :
      (Q.val.transpose).mulVec (Q.val.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec]
    have horth : Q.val.transpose * Q.val = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.UnitaryGroup.star_mul_self Q
    rw [horth, Matrix.one_mulVec]
  have herr (D : Matrix (Fin d) (Fin m) ℝ) (z : Fin d → ℝ) (η : Fin m → ℝ) :
      trueMean A B Q.val (Q.val.mulVec z) (condMeanAct μ z + η) +
        D.mulVec ((condMeanAct μ z + η) - condMeanAct μ (Q.val.transpose.mulVec (Q.val.mulVec z))) -
        trueMean A B Q.val (Q.val.mulVec z) (condMeanAct μ z + η) = D.mulVec η := by
    rw [hrot]
    abel_nf
  let perturb (D : Matrix (Fin d) (Fin m) ℝ) := fun y a =>
    trueMean A B Q.val y a + D.mulVec (a - condMeanAct μ (Q.val.transpose.mulVec y))
  have hcont (D) : Continuous (Function.uncurry (perturb D)) := by
    unfold perturb Function.uncurry trueMean condMeanAct
    fun_prop
  have hcf (D) : cfError A B μ Q.val (perturb D) =
      ∫⁻ p : (Fin d → ℝ) × (Fin m → ℝ), ENNReal.ofReal (sqNorm (D.mulVec p.2)) ∂((stdGauss d).prod (stdGauss m)) := by
    apply lintegral_congr_ae
    exact .of_forall fun p => congrArg (fun v => ENNReal.ofReal (sqNorm v)) (herr D p.1 p.2)
  haveI : NeZero d := ⟨by omega⟩
  let D (t : ℝ) : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j => if i=0 ∧ j=0 then t else 0
  have rank (t) (v : Fin m → ℝ) (i : Fin d) :
      (D t).mulVec v i = if i=0 then t * v 0 else 0 := by
    by_cases hi : i = 0 <;> simp [D, Matrix.mulVec_apply_eq_sum, hi, ite_mul]
  have energy (t) (v : Fin m → ℝ) : sqNorm ((D t).mulVec v) = t^2 * v 0 ^ 2 := by
    simp [sqNorm, rank, ite_pow, mul_pow]
  have cf (t) : cfError A B μ Q.val (perturb (D t)) = ENNReal.ofReal (t^2) := by
    rw [hcf]
    simp_rw [energy]
    rw [lintegral_prod (f := fun p : (Fin d → ℝ) × (Fin m → ℝ) => ENNReal.ofReal (t^2 * p.2 0 ^2)) (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (((coord (0 : Fin m)).integrable_sq).const_mul _)
      (.of_forall fun v => mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul]
    simp [pow_two, gram]
  suffices onp : ∀ t, onPolicyExcess A B μ ν Q.val (perturb (D t)) = ENNReal.ofReal (t^2 * σ^2) by
    refine ⟨cov, hmargin cov, ?_, ?_⟩
    · intro hσ δ hδ
      let t := Real.sqrt δ / σ
      have ht : t^2 = δ / σ^2 := by simp [t, div_pow, Real.sq_sqrt hδ.le]
      refine ⟨_, hcls (D t), hcont _, ?_, (cf t).trans (congrArg ENNReal.ofReal ht)⟩
      rw [onp, ht, div_mul_cancel₀ _ (pow_ne_zero _ hσ.ne')]
    · intro hσ
      refine ⟨_, hcls (D 1), hcont _, ?_, ?_⟩
      · exact (onp 1).trans (by simp [hσ])
      · exact (cf 1).trans (by norm_num)
  -- Compute the square loss difference under the independent transition noise.
  intro t
  change onPolicyExcess A B μ ν Q.val (perturb (D t)) = _
  letI := htr.isGaussian_noise
  let N := fun x : Fin d → ℝ => Q.val.mulVec x
  let R := fun w : (Fin d → ℝ) × (Fin m → ℝ) => (D t).mulVec (w.2 - condMeanAct μ w.1)
  have pull (p) (i) : R (T p) i = (if i=0 then t*σ else 0) * p.2 0 := by
    simp [R, T, regμ, rank, ite_mul, mul_assoc]
  let u := fun i : Fin d => if i=0 then t*σ else 0
  have r2 (i) : MemLp (fun w => R w i) 2 μ := by
    change MemLp _ 2 (Measure.map T P)
    rw [memLp_map_measure_iff (by dsimp [R, condMeanAct]; fun_prop) mt.measurable.aemeasurable]
    change MemLp (fun p => R (T p) i) 2 P
    simp_rw [pull]
    exact ((coord (0 : Fin m)).comp_measurePreserving (measurePreserving_snd (μ := stdGauss d) (ν := stdGauss m))).const_mul _
  have pullInt (f : ℝ → ℝ) (hf : Continuous f) (i : Fin d) :
      ∫ w, f (R w i) ∂μ = ∫ y, f (u i * y 0) ∂(stdGauss m) := by
    rw [← mapμ, integral_map mt.measurable.aemeasurable (by dsimp [R, condMeanAct]; fun_prop)]
    simp_rw [pull]
    change (∫ p, f (u i * p.2 0) ∂((stdGauss d).prod (stdGauss m))) = _
    rw [integral_fun_snd (fun y : Fin m → ℝ => f (u i * y 0))]
    simp
  have rm (i) : ∫ w, R w i ∂μ = 0 := by
    have h := pullInt id continuous_id i
    simpa [integral_const_mul, mean] using h
  have rs (i) : ∫ w, R w i ^ 2 ∂μ = u i ^ 2 := by
    have h := pullInt (fun x => x^2) (by fun_prop) i
    simp only [mul_pow, integral_const_mul] at h
    simpa [pow_two, gram] using h
  have n2 (i) : MemLp (fun x => N x i) 2 ν := by
    simp_rw [N, Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum _ fun j _ => ((IsGaussian.memLp_id ν 2 (by simp)).eval j).const_mul _
  have truev (z a) : trueMean A B Q.val (Q.val.mulVec z) a =
      Q.val.mulVec (A.mulVec z + B.mulVec a) := by
    simp only [trueMean, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, hrot]
  have residual (ω : Sample d m) : Q.val.mulVec (nextState A B ω) -
      trueMean A B Q.val (Q.val.mulVec ω.1.1) ω.1.2 = N ω.2 := by
    rw [truev, nextState, Matrix.mulVec_add, add_sub_cancel_left]
  have pert (ω : Sample d m) : Q.val.mulVec (nextState A B ω) -
      perturb (D t) (Q.val.mulVec ω.1.1) ω.1.2 = N ω.2 - R ω.1 := by
    simp only [perturb, hrot, ← sub_sub, residual, R]
  let W := μ.prod ν
  have nh (i) : MemLp (fun p : Sample d m => N p.2 i) 2 W :=
    (n2 i).comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := ν))
  have rh (i) : MemLp (fun p : Sample d m => R p.1 i) 2 W :=
    (r2 i).comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
  have square (i) : ∫ p : Sample d m, (N p.2 i - R p.1 i)^2 ∂W =
      (∫ p : Sample d m, N p.2 i ^2 ∂W) + u i^2 := by
    have ex (p : Sample d m) : (N p.2 i - R p.1 i)^2 =
        N p.2 i ^2 + R p.1 i ^2 - 2 * (R p.1 i * N p.2 i) := by ring
    simp_rw [ex]
    rw [integral_sub (f := fun p : Sample d m => N p.2 i ^2 + R p.1 i ^2) (g := fun p : Sample d m => 2 * (R p.1 i * N p.2 i)) ((nh i).integrable_sq.add (rh i).integrable_sq)
      (((rh i).integrable_mul (nh i)).const_mul 2), integral_add (f := fun p : Sample d m => N p.2 i ^2) (g := fun p : Sample d m => R p.1 i ^2) (nh i).integrable_sq (rh i).integrable_sq,
      integral_const_mul, integral_prod_mul (fun w => R w i) (fun x => N x i), rm,
      integral_fun_fst (fun w => R w i ^2), rs]
    simp
  have normInt (X : Sample d m → Fin d → ℝ) (hX : ∀ i, MemLp (fun p => X p i) 2 W) :
      (∫⁻ p, ENNReal.ofReal (sqNorm (X p)) ∂W) = ENNReal.ofReal (∑ i, ∫ p, X p i ^2 ∂W) := by
    unfold sqNorm
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => (hX i).integrable_sq)
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      integral_finsetSum _ fun i _ => (hX i).integrable_sq]
  unfold onPolicyExcess
  simp_rw [pert, residual]
  rw [normInt (fun p => N p.2 - R p.1) (fun i => (nh i).sub (rh i)), normInt (fun p => N p.2) nh]
  simp only [Pi.sub_apply, square, Finset.sum_add_distrib]
  have hbase : 0 ≤ ∑ i, ∫ p : Sample d m, N p.2 i ^2 ∂W :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun p => sq_nonneg _
  rw [ENNReal.ofReal_add hbase (Finset.sum_nonneg fun i _ => sq_nonneg _), ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  simp [u, ite_pow, mul_pow]

end ControlledWorldModels
