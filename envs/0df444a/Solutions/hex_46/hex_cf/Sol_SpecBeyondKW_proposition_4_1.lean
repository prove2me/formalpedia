-- Prove2me | solution 1 for SpecBeyondKW.proposition_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:23:19.52961+00:00
-- url     : https://prove2.me/submissions/ceb2508c-d0f6-4dbe-a3b6-997997a3909e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma
import Theorems.hex_25.hex_e3.Thm_SpecBeyondKW_lemma_4_6
import Theorems.hex_31.hex_da.Thm_HKOT23_BHH_local_haar_moments

noncomputable section
open Matrix MeasureTheory ProbabilityTheory MixedCloning.Optimal Set Equiv
open scoped Matrix MatrixOrder CFC Matrix.Norms.L2Operator ComplexConjugate ComplexOrder ENNReal
namespace SpecBeyondKW

private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem continuous_gpsEst_entry {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (x y : a) : Continuous (fun v : a → ℂ => gpsEst n v x y) := by
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem weighted_gps_integrable {a : Type} [Fintype a] [DecidableEq a]
    (h : 0 < Fintype.card a) (n : ℕ) (u : a → ℂ) (x y : a) :
    Integrable (fun v => (hayashiWeight n u v : ℂ) * gpsEst n v x y) (unifPure a) := by
  rw [unifPure_eq_map_firstColumn h]
  have hc := (Complex.continuous_ofReal.comp (continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id)).mul
    (continuous_gpsEst_entry n x y)
  apply (integrable_map_measure hc.aestronglyMeasurable (continuous_firstColumn h).measurable.aemeasurable).mpr
  exact (hc.comp (continuous_firstColumn h)).integrable_of_hasCompactSupport isClosed_closure.isCompact


private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]


private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (_hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]






private theorem isSubGamma_map_iff {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {X : β → ℝ} (hX : Measurable X) (v c : ℝ) :
    IsSubGamma (μ.map f) X v c ↔ IsSubGamma μ (X ∘ f) v c := by
  have hmean : (∫ x, X x ∂μ.map f) = ∫ x, (X ∘ f) x ∂μ :=
    integral_map hf.aemeasurable hX.aestronglyMeasurable
  unfold IsSubGamma
  rw [Measure.isProbabilityMeasure_map_iff hf.aemeasurable,
    integrable_map_measure hX.aestronglyMeasurable hf.aemeasurable, hmean]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  have hm : Measurable (fun x => Real.exp (t * (X x - ∫ x, (X ∘ f) x ∂μ))) :=
    (measurable_const.mul (hX.sub measurable_const)).exp
  rw [integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hm.aestronglyMeasurable]
  rfl




private theorem gamma_mean_self {a : ℝ} (ha : 0 < a) :
    Integrable (id : ℝ → ℝ) (gammaMeasure a a) ∧ ∫ x, x ∂gammaMeasure a a = 1 := by
  let ν := gammaMeasure (a+1) a
  let μ := gammaMeasure a a
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure (by linarith) ha
  have hn (x : ℝ) : gammaPDF a a x * ENNReal.ofReal x = gammaPDF (a+1) a x := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.Gamma_add_one ha.ne', show a + 1 - 1 = a by ring,
        Real.rpow_add_one ha.ne']
      by_cases hx' : x = 0
      · subst x
        simp [Real.zero_rpow ha.ne']
      · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx')
        have hxpow : x ^ a = x ^ (a - 1) * x := by
          conv_lhs => rw [show a = a - 1 + 1 by ring, Real.rpow_add_one hxp.ne']
        rw [hxpow]
        field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne']
    · rw [gammaPDF_of_neg (lt_of_not_ge hx), gammaPDF_of_neg (lt_of_not_ge hx), zero_mul]
  have hmeas : Measurable (gammaPDF a a) := by
    exact (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hpos : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    change (gammaMeasure a a) {x | ¬0 ≤ x} = 0
    simp only [not_le]
    change (gammaMeasure a a) (Iio 0) = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    rw [setLIntegral_congr_fun measurableSet_Iio (fun x hx => gammaPDF_of_neg hx), lintegral_zero]
  have hL : (∫⁻ x, ENNReal.ofReal x ∂μ) = 1 := by
    unfold μ gammaMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal x)]
    simp_rw [Pi.mul_apply, hn]
    exact lintegral_gammaPDF_eq_one (by linarith) ha
  constructor
  · refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖x‖ₑ ∂μ) < ∞
    refine (show (∫⁻ x, ‖x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal x ∂μ from ?_).trans_lt
      (hL.trans_lt ENNReal.one_lt_top)
    apply lintegral_congr_ae
    filter_upwards [hpos] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg hx]
  · rw [integral_eq_lintegral_of_nonneg_ae hpos measurable_id.aestronglyMeasurable, hL]
    simp





open scoped ProbabilityTheory

private theorem compare_centered_exponential_gamma {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (a t : ℝ) (ha : 0 < a)
    (hZ : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (t * (p.1.1 * p.1.2 - p.2.1 * p.2.2)))
      (((gammaMeasure a a).prod μ).prod ((gammaMeasure a a).prod μ))) :
    Integrable (fun x => Real.exp (t * (x - ∫ y, y ∂μ))) μ ∧
      (∫ x, Real.exp (t * (x - ∫ y, y ∂μ)) ∂μ) ≤
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Real.exp (t * (p.1.1 * p.1.2 - p.2.1 * p.2.2))
        ∂(((gammaMeasure a a).prod μ).prod ((gammaMeasure a a).prod μ)) := by
  let γ := gammaMeasure a a
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ha ha
  let ν := γ.prod μ
  let H (p : (ℝ × ℝ) × (ℝ × ℝ)) := Real.exp (t * (p.1.1 * p.1.2 - p.2.1 * p.2.2))
  let M := ∫ y, y ∂μ
  let F (x : ℝ) := Real.exp (t * (x - M))
  let K (p : ℝ × ℝ) := ∫ q, H (p,q) ∂ν
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ha ha
  obtain ⟨hγ, hγmean⟩ := gamma_mean_self ha
  have hνQ : Integrable (fun q : ℝ × ℝ => q.1 * q.2) ν := hγ.mul_prod hμ
  have hνmean : (∫ q : ℝ × ℝ, q.1 * q.2 ∂ν) = M := by
    have h := integral_prod_mul (μ := γ) (ν := μ) (id : ℝ → ℝ) (id : ℝ → ℝ)
    change _ = (∫ x, x ∂γ) * M at h
    rw [show (∫ x, x ∂γ) = 1 from hγmean, one_mul] at h
    exact h
  have hK : Integrable K ν := hZ.integral_prod_left
  let B (p : ℝ × ℝ) := Real.exp (t * (p.1 * p.2 - M))
  have hBmeas : Measurable B := by unfold B; fun_prop
  have hBbound : B ≤ᵐ[ν] K := by
    filter_upwards [hZ.prod_right_ae] with p hp
    have hp_int : Integrable (fun q : ℝ × ℝ => t * (p.1 * p.2 - q.1 * q.2)) ν :=
      ((integrable_const _).sub hνQ).const_mul _
    have h := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hp_int hp
    rw [integral_const_mul, integral_sub (integrable_const _) hνQ, integral_const, probReal_univ,
      one_smul, hνmean] at h
    exact h
  have hB : Integrable B ν := Integrable.mono' hK hBmeas.aestronglyMeasurable <|
    hBbound.mono fun p hp => (show ‖B p‖ = B p by simp [B]).trans_le hp
  let J (x : ℝ) := ∫ g, B (g,x) ∂γ
  have hJ : Integrable J μ := hB.integral_prod_right
  have hJF : F ≤ᵐ[μ] J := by
    filter_upwards [hB.prod_left_ae] with x hx
    have hxint : Integrable (fun g : ℝ => t * (g * x - M)) γ := ((hγ.mul_const _).sub (integrable_const _)).const_mul _
    have h := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hxint hx
    have hgm : Integrable (fun g : ℝ => g * x) γ := hγ.mul_const x
    rw [integral_const_mul, integral_sub hgm (integrable_const _), integral_mul_const,
      show (∫ g : ℝ, g ∂γ) = 1 from hγmean, integral_const, probReal_univ, one_smul, one_mul] at h
    exact h
  have hFmeas : Measurable F := by unfold F; fun_prop
  have hF : Integrable F μ := Integrable.mono' hJ hFmeas.aestronglyMeasurable <|
    hJF.mono fun x hx => (show ‖F x‖ = F x by simp [F]).trans_le hx
  refine ⟨hF, ?_⟩
  change (∫ x, F x ∂μ) ≤ ∫ p, H p ∂ν.prod ν
  calc
    _ ≤ ∫ x, J x ∂μ := integral_mono_ae hF hJ hJF
    _ = ∫ p, B p ∂ν := (integral_prod_symm B hB).symm
    _ ≤ ∫ p, K p ∂ν := integral_mono_ae hB hK hBbound
    _ = _ := (integral_prod H hZ).symm





private theorem subGamma_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v c : ℝ} (h : IsSubGamma μ X v c) (a : ℝ) :
    IsSubGamma μ (fun x => X x - a) v c := by
  have := h.1
  have hint : Integrable (fun x => X x - a) μ := h.2.1.sub (integrable_const a)
  have hmean : (∫ x, (X x - a) ∂μ) = (∫ x, X x ∂μ) - a := by
    rw [integral_sub h.2.1 (integrable_const a), integral_const, probReal_univ, one_smul]
  refine ⟨h.1, hint, fun t ht => ?_⟩
  rw [hmean]
  have he (x : Ω) : X x - a - ((∫ x, X x ∂μ) - a) = X x - ∫ x, X x ∂μ := by ring
  simp_rw [he]
  exact h.2.2 t ht

private theorem subGamma_diff_same_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {vX vY c : ℝ} (hX : IsSubGamma μ X vX c) (hY : IsSubGamma μ Y vY c) :
    IsSubGamma μ (fun x => X x - Y x) (2 * (vX + vY)) (2*c) := by
  have := hX.1
  refine ⟨hX.1, hX.2.1.sub hY.2.1, fun t ht => ?_⟩
  have ht' : c * |2*t| < 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith only [ht]
  have ht'' : c * |-(2*t)| < 1 := by rwa [abs_neg]
  let mX := ∫ x, X x ∂μ
  let mY := ∫ x, Y x ∂μ
  let A (x : Ω) := Real.exp (t * (X x - mX))
  let B (x : Ω) := Real.exp (-t * (Y x - mY))
  have hA := hX.2.2 (2*t) ht'
  have hB := hY.2.2 (-(2*t)) ht''
  have hAsq : (fun x => A x ^ 2) = fun x => Real.exp ((2*t) * (X x - mX)) := by
    funext x
    dsimp only [A]
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hBsq : (fun x => B x ^ 2) = fun x => Real.exp (-(2*t) * (Y x - mY)) := by
    funext x
    dsimp only [B]
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hAint : Integrable (fun x => A x ^ 2) μ := hAsq.symm ▸ hA.1
  have hBint : Integrable (fun x => B x ^ 2) μ := hBsq.symm ▸ hB.1
  have hmA : MemLp A 2 μ := (memLp_two_iff_integrable_sq ((aemeasurable_const.mul (hX.2.1.aemeasurable.sub aemeasurable_const)).exp.aestronglyMeasurable)).mpr hAint
  have hmB : MemLp B 2 μ := (memLp_two_iff_integrable_sq ((aemeasurable_const.mul (hY.2.1.aemeasurable.sub aemeasurable_const)).exp.aestronglyMeasurable)).mpr hBint
  have hAB : Integrable (fun x => A x * B x) μ := hmA.integrable_mul hmB
  have hEq (x : Ω) : Real.exp (t * (X x - Y x - (mX - mY))) = A x * B x := by
    dsimp only [A, B]
    rw [← Real.exp_add]
    ring_nf
  rw [integral_sub hX.2.1 hY.2.1]
  change Integrable (fun x => Real.exp (t * (X x - Y x - (mX - mY)))) μ ∧
    (∫ x, Real.exp (t * (X x - Y x - (mX - mY))) ∂μ) ≤ _
  simp_rw [hEq]
  refine ⟨hAB, ?_⟩
  have hAsup : (∫ x, A x ^ 2 ∂μ) ≤ Real.exp (vX * (2*t)^2 / (2*(1-c*|2*t|))) := by rw [hAsq]; exact hA.2
  have hBsup : (∫ x, B x ^ 2 ∂μ) ≤ Real.exp (vY * (2*t)^2 / (2*(1-c*|2*t|))) := by
    rw [hBsq]; simpa only [neg_sq, abs_neg] using hB.2
  calc
    _ ≤ Real.sqrt (∫ x, A x ^ 2 ∂μ) * Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
      have Ha : ‖hmA.toLp A‖ ^ 2 = ∫ x, A x ^ 2 ∂μ := by
        rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
        simp only [RCLike.re_to_real]
        apply integral_congr_ae
        filter_upwards [hmA.coeFn_toLp] with x hx
        simp [hx, pow_two]
      have Hb : ‖hmB.toLp B‖ ^ 2 = ∫ x, B x ^ 2 ∂μ := by
        rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
        simp only [RCLike.re_to_real]
        apply integral_congr_ae
        filter_upwards [hmB.coeFn_toLp] with x hx
        simp [hx, pow_two]
      have H : inner ℝ (hmA.toLp A) (hmB.toLp B) = ∫ x, A x * B x ∂μ := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hmA.coeFn_toLp, hmB.coeFn_toLp] with x hx hy
        simp [hx, hy, mul_comm]
      rw [← H, ← Ha, ← Hb, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact real_inner_le_norm _ _
    _ ≤ _ := by
      refine (mul_le_mul (Real.sqrt_le_sqrt hAsup) (Real.sqrt_le_sqrt hBsup) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      have hExp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
        conv_lhs => rw [show x = (2 : ℕ) * (x/2) by push_cast; ring, Real.exp_nat_mul, Real.sqrt_sq (Real.exp_nonneg _)]
      rw [hExp, hExp, ← Real.exp_add]
      congr 1
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      field_simp



private theorem hayashi_probability {D n : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (hu : IsUnitVec u) :
    IsProbabilityMeasure (hayashiLaw n u) := by
  let μ := unifPure (Fin D)
  let a := Fin D
  have hd : 0 < Fintype.card a := by simpa [a] using hD
  let W := fun v : a → ℂ => hayashiWeight n u v
  have hW : Continuous W := continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hnon (v : a → ℂ) : 0 ≤ W v := by unfold W hayashiWeight; positivity
  have hInt : Integrable W μ := by
    rw [show μ = (haar (Fintype.card a)).map (firstColumn hd) from unifPure_eq_map_firstColumn hd]
    apply (integrable_map_measure hW.aestronglyMeasurable (continuous_firstColumn hd).measurable.aemeasurable).mpr
    exact (hW.comp (continuous_firstColumn hd)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hMoment := transportHaarMoments @HKOT23.BHH.local_haar_moments hd n
  have h := moment_overlap n u hu (fun i j => (hMoment i j).1) (fun i j => (hMoment i j).2)
  have hmean : (∫ v, (W v : ℂ) ∂μ) = 1 := by
    simp only [W, hayashiWeight, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [integral_const_mul, h, ← mul_assoc]
    exact weight_normalizer hd
  have hmeanReal : (∫ v, W v ∂μ) = 1 := by
    rw [integral_complex_ofReal] at hmean
    exact_mod_cast hmean
  constructor
  unfold hayashiLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ v, ENNReal.ofReal (W v) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hnon), hmeanReal, ENNReal.ofReal_one]

private theorem y_integrable {D n : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (O : Matrix (Fin D) (Fin D) ℂ) :
    Integrable (id : ℝ → ℝ) (yLaw D n O u) := by
  let a := Fin D
  let Y := fun v : a → ℂ => ((n + D : ℝ) / n) * rtr (O * MixedCloning.Optimal.pure v)
  have hY : Continuous Y := by
    apply continuous_const.mul
    apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    apply continuous_const.matrix_mul
    apply continuous_matrix
    intro i j
    simp only [MixedCloning.Optimal.pure]
    fun_prop
  change Integrable id ((hayashiLaw n u).map Y)
  apply (integrable_map_measure measurable_id.aestronglyMeasurable hY.measurable.aemeasurable).mpr
  change Integrable Y (hayashiLaw n u)
  let W := fun v : a → ℂ => hayashiWeight n u v
  have hW : Continuous W := continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hnon (v : a → ℂ) : 0 ≤ W v := by unfold W hayashiWeight; positivity
  unfold hayashiLaw
  rw [integrable_withDensity_iff_integrable_smul₀' hW.measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hnon _), smul_eq_mul]
  have hd : 0 < Fintype.card a := by simpa [a] using hD
  rw [unifPure_eq_map_firstColumn hd]
  have h := hW.mul hY
  exact (integrable_map_measure h.aestronglyMeasurable (continuous_firstColumn hd).measurable.aemeasurable).mpr <|
    (h.comp (continuous_firstColumn hd)).integrable_of_hasCompactSupport isClosed_closure.isCompact

private theorem pure_subgamma_posSemidef {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ)
    (hu : IsUnitVec u) (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) :
    IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v))
      ((2 * rtr (O * O) + 4 * n * rtr (O * O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2)
      (1 / (n : ℝ)) := by
  have hprob := hayashi_probability (n := n) hD u hu
  let μ := yLaw D n O u
  let Y := fun v : Fin D → ℂ => ((n + D : ℝ) / n) * rtr (O * MixedCloning.Optimal.pure v)
  have hY : Measurable Y := by
    apply Measurable.mul measurable_const
    apply Complex.continuous_re.measurable.comp
    apply Continuous.measurable
    apply Continuous.matrix_trace
    apply continuous_const.matrix_mul
    apply continuous_matrix
    intro i j
    simp only [MixedCloning.Optimal.pure]
    fun_prop
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hY.aemeasurable
  let a : ℝ := n + D
  have ha : 0 < a := by dsimp [a]; positivity
  let γ := gammaMeasure a a
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ha ha
  let ν := γ.prod μ
  let f : ℝ × ℝ → ℝ := fun q => q.1 * q.2
  have hf : Measurable f := by unfold f; fun_prop
  have hmap : (zLaw D n O u).prod (zLaw D n O u) = (ν.prod ν).map (Prod.map f f) := by
    change (ν.map f).prod (ν.map f) = _
    exact Measure.map_prod_map _ _ hf hf
  have hSub : IsSubGamma μ id
      ((2 * rtr (O * O) + 4 * n * rtr (O * O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2) (1 / (n : ℝ)) := by
    refine ⟨hμ, y_integrable hD u O, fun t ht => ?_⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ht' : |t| < n := by
      rw [one_div, inv_mul_eq_div, div_lt_iff₀ hn', one_mul] at ht
      exact ht
    obtain ⟨hE, hmgf⟩ := lemma_4_6 D n hD hn u hu O hO hOn t ht'
    rw [hmap] at hE hmgf
    have hmeas : Measurable (fun p : ℝ × ℝ => Real.exp (t * (p.1 - p.2))) := by fun_prop
    have hc := compare_centered_exponential_gamma (y_integrable hD u O) a t ha
      ((integrable_map_measure hmeas.aestronglyMeasurable (hf.prodMap hf).aemeasurable).mp hE)
    refine ⟨hc.1, hc.2.trans ?_⟩
    rw [integral_map (hf.prodMap hf).aemeasurable hmeas.aestronglyMeasurable] at hmgf
    refine hmgf.trans_eq ?_
    congr 1
    rw [one_div, inv_mul_eq_div]
    have hd : 1 - |t| / (n : ℝ) ≠ 0 := by
      have := (div_lt_one hn').2 ht'
      linarith
    field_simp
    <;> ring
  have hPure := (isSubGamma_map_iff (hayashiLaw n u) hY measurable_id _ _).mp hSub
  have hshift := subGamma_shift hPure ((rtr O) / (n : ℝ))
  have htrace (v : Fin D → ℂ) : rtr (O * gpsEst n v) = Y v - rtr O / (n : ℝ) := by
    unfold gpsEst rtr Y
    simp only [mul_sub, mul_smul_comm, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Fintype.card_fin]
    rw [← Complex.ofReal_natCast D, ← Complex.ofReal_natCast n, ← Complex.ofReal_add,
      ← Complex.ofReal_div, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change _ = (↑n + ↑D) / (↑n : ℝ) * (O * MixedCloning.Optimal.pure v).trace.re - O.trace.re / ↑n
    ring
  simp_rw [htrace]
  exact hshift

end SpecBeyondKW

open SpecBeyondKW

set_option maxHeartbeats 400000 in
theorem solution (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hOn : opNorm O ≤ 1) :
    let vpar : ℝ := (2 * rtr (O * O) + 4 * n * rtr (O * O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2
    let c : ℝ := 1 / (n : ℝ)
    (O.PosSemidef → IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v)) vpar c) ∧
      (O.IsHermitian → IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v)) (2 * vpar) (2 * c)) := by
  constructor
  · exact fun hO => pure_subgamma_posSemidef hD hn u hu O hO hOn
  · intro hO
    let P := O⁺
    let N := O⁻
    have hPN : P - N = O := CFC.posPart_sub_negPart O (Matrix.isHermitian_iff_isSelfAdjoint.mp hO)
    have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)
    have hN : N.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _)
    have hPn : opNorm P ≤ 1 := (CStarAlgebra.norm_posPart_le O).trans hOn
    have hNn : opNorm N ≤ 1 := (CStarAlgebra.norm_negPart_le O).trans hOn
    have hPC := pure_subgamma_posSemidef hD hn u hu P hP hPn
    have hNC := pure_subgamma_posSemidef hD hn u hu N hN hNn
    have hs := subGamma_diff_same_scale hPC hNC
    have hV (A B : Matrix (Fin D) (Fin D) ℂ) : rtr (A + B) = rtr A + rtr B := by
      unfold rtr
      rw [Matrix.trace_add, Complex.add_re]
    have hSq : O*O = P*P + N*N := by
      rw [← hPN, sub_mul, mul_sub, mul_sub, show P * N = 0 from CFC.posPart_mul_negPart O,
        show N * P = 0 from CFC.negPart_mul_posPart O, sub_zero, zero_sub, sub_neg_eq_add]
    have hf (v : Fin D → ℂ) : rtr (P * gpsEst n v) - rtr (N * gpsEst n v) = rtr (O * gpsEst n v) := by
      rw [← hPN, sub_mul]
      unfold rtr
      rw [Matrix.trace_sub, Complex.sub_re]
    have hv : (2 * rtr (P*P) + 4 * n * rtr (P*P * MixedCloning.Optimal.pure u)) / (n : ℝ)^2 +
        (2 * rtr (N*N) + 4 * n * rtr (N*N * MixedCloning.Optimal.pure u)) / (n : ℝ)^2 =
        (2 * rtr (O*O) + 4 * n * rtr (O*O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2 := by
      rw [hSq, add_mul, hV, hV]
      ring
    simp_rw [hf, hv] at hs
    exact hs
