-- Prove2me | solution 1 for UnstructuredDemand.case1_lm_parameter_distance
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:28:40.99052+00:00
-- url     : https://prove2.me/submissions/5fceff13-1dee-44ac-9115-fe1449e6ccc8

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

-- ===== part A =====


open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace UDCex

/-- sign of a coin -/
def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> norm_num [sg]
@[simp] lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]
lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]

lemma measurable_sg : Measurable sg := measurable_of_countable _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {c : ℕ → Ω → Bool}

/-- fair coin law -/
def FairCoins (μ : Measure Ω) (c : ℕ → Ω → Bool) : Prop :=
  (∀ k, Measurable (c k)) ∧ iIndepFun c μ ∧ ∀ k, μ.map (c k) = (PMF.uniformOfFintype Bool).toMeasure

lemma integral_coin (hc : FairCoins μ c) (k : ℕ) (f : Bool → ℝ) :
    ∫ ω, f (c k ω) ∂μ = (f true + f false) / 2 := by
  have h1 : ∫ ω, f (c k ω) ∂μ = ∫ b, f b ∂(μ.map (c k)) := by
    rw [integral_map (hc.1 k).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
  rw [h1, hc.2.2 k, PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
  ring

lemma integral_sg (hc : FairCoins μ c) (k : ℕ) : ∫ ω, sg (c k ω) ∂μ = 0 := by
  rw [integral_coin hc k sg]; norm_num [sg]

lemma integral_sg_mul (hc : FairCoins μ c) {a b : ℕ} (hab : a ≠ b) :
    ∫ ω, sg (c a ω) * sg (c b ω) ∂μ = 0 := by
  have hind : IndepFun (c a) (c b) μ := hc.2.1.indepFun hab
  have h2 : IndepFun (fun ω => sg (c a ω)) (fun ω => sg (c b ω)) μ :=
    hind.comp measurable_sg measurable_sg
  have := h2.integral_mul_eq_mul_integral
    ((measurable_sg.comp (hc.1 a)).aestronglyMeasurable)
    ((measurable_sg.comp (hc.1 b)).aestronglyMeasurable)
  simp only [Pi.mul_apply] at this
  rw [this, integral_sg hc]; ring

lemma integrable_sg_fun (hc : FairCoins μ c) (k : ℕ) (f : Bool → ℝ) :
    Integrable (fun ω => f (c k ω)) μ := by
  refine Integrable.of_bound (C := |f true| + |f false|)
    ((measurable_of_countable f).comp (hc.1 k)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  cases c k ω <;> simp [Real.norm_eq_abs]

/-- second moment of a sum of signs -/
lemma integral_sum_sq (hc : FairCoins μ c) (idx : ℕ → ℕ) (hidx : Function.Injective idx)
    (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, sg (c (idx i) ω)) ^ 2 ∂μ = n := by
  have hexp : ∀ ω, (∑ i ∈ Finset.range n, sg (c (idx i) ω)) ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, sg (c (idx i) ω) * sg (c (idx j) ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  have hint : ∀ i j, Integrable (fun ω => sg (c (idx i) ω) * sg (c (idx j) ω)) μ := by
    intro i j
    refine Integrable.of_bound (C := 1)
      ((measurable_sg.comp (hc.1 _)).mul (measurable_sg.comp (hc.1 _))).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sg, abs_sg]; norm_num
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  have : ∀ i ∈ Finset.range n, ∫ ω, ∑ j ∈ Finset.range n, sg (c (idx i) ω) * sg (c (idx j) ω) ∂μ = 1 := by
    intro i hi
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact integral_sg_mul hc (fun h => hji (hidx h).symm)
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl this]; simp

/-- Chebyshev/Markov for the sum of signs -/
lemma meas_sum_sq_ge (hc : FairCoins μ c) (idx : ℕ → ℕ) (hidx : Function.Injective idx)
    (n : ℕ) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a ≤ (∑ i ∈ Finset.range n, sg (c (idx i) ω)) ^ 2} ≤ n / a := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => (∑ i ∈ Finset.range n, sg (c (idx i) ω)) ^ 2)
    (Filter.Eventually.of_forall (fun ω => by positivity)) ?_ a
  · rw [integral_sum_sq hc idx hidx n] at hm
    rw [le_div_iff₀ ha]; linarith
  · refine Integrable.of_bound (C := (n : ℝ) ^ 2) ?_ ?_
    · exact (Finset.measurable_sum _ (fun i _ => measurable_sg.comp (hc.1 _))).pow_const 2
        |>.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      have : |∑ i ∈ Finset.range n, sg (c (idx i) ω)| ≤ n := by
        calc _ ≤ ∑ i ∈ Finset.range n, |sg (c (idx i) ω)| := Finset.abs_sum_le_sum_abs _ _
          _ = n := by simp [abs_sg]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2

end UDCex

-- ===== part B =====


open Filter MeasureTheory ProbabilityTheory UnstructuredDemand
open scoped Topology ENNReal

namespace UDCex

noncomputable def Lagg : Vec 2 →L[ℝ] Vec 1 :=
  ContinuousLinearMap.pi (fun _ : Fin 1 => (4:ℝ) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))
noncomputable def Lmic : Vec 2 →L[ℝ] Vec 1 :=
  ContinuousLinearMap.pi (fun _ : Fin 1 =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))

@[simp] lemma Lagg_apply (g : Vec 2) (k : Fin 1) : Lagg g k = 4 * (g 0 + g 1) := by
  simp [Lagg]; ring
@[simp] lemma Lmic_apply (g : Vec 2) (k : Fin 1) : Lmic g k = g 0 - g 1 := by
  simp [Lmic]

lemma jacobian_affine {d q : ℕ} (b : Vec q) (L : Vec d →L[ℝ] Vec q) (x : Vec d) :
    jacobian (fun g => b + L g) x = Matrix.of fun i j => L (Pi.single j 1) i := by
  have : fderiv ℝ (fun g => b + L g) x = L := (L.hasFDerivAt.const_add b).fderiv
  unfold jacobian; rw [this]; rfl

lemma jacobian_clm {d q : ℕ} (L : Vec d →L[ℝ] Vec q) (x : Vec d) :
    jacobian (fun g => L g) x = Matrix.of fun i j => L (Pi.single j 1) i := by
  unfold jacobian; rw [L.fderiv]; rfl

noncomputable def Cn (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)
noncomputable def sPar : ℝ := 3 / 5
noncomputable def uVec : Vec 2 := ![1, -1]
noncomputable def δv (n : ℕ) : Vec 2 := (sPar * Cn n / Real.sqrt n) • uVec

variable {Ω : Type*} [MeasurableSpace Ω]

def ξ (c : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) : ℝ := sg (c (2 * i) ω)
def η (c : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) : ℝ := sg (c (2 * i + 1) ω)

noncomputable def χ : Vec 1 → Vec 0 := fun _ => 0

noncomputable def Ex (c : ℕ → Ω → Bool) : Case1Experiment Ω 2 1 1 1 1 where
  Γ := Set.univ
  γ0 := 0
  γHat n _ := δv n
  marketState i ω := fun _ => ξ c i ω
  marketK _ _ _ := 0
  aggregateMoment i g ω := (fun _ => ξ c i ω) + Lagg g
  microObs _ i ω := fun _ => η c i ω
  microModel _ g _ := Lmic g
  microN _ n := n
  conditioning := ⨆ t : Fin 1, MeasurableSpace.comap
      (fun ω => χ ((fun i ω => (fun _ => ξ c i ω : Vec 1)) (t : ℕ) ω)) inferInstance
  r _ := 1
  microCov _ _ := 1

lemma Ex_conditioning (c : ℕ → Ω → Bool) : (Ex c).conditioning = ⊥ := by
  simp [Ex, χ]

/-- sample sums -/
def asum (c : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, ξ c i ω
def bsum (c : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, η c i ω

lemma sum_fin_ξ (c : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    ∑ i : Fin n, ξ c i ω = asum c n ω := Fin.sum_univ_eq_sum_range (fun i => ξ c i ω) n
lemma sum_fin_η (c : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    ∑ i : Fin n, η c i ω = bsum c n ω := Fin.sum_univ_eq_sum_range (fun i => η c i ω) n

@[simp] lemma ξ_sq (c : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) : ξ c i ω * ξ c i ω = 1 := by simp [ξ]
@[simp] lemma η_sq (c : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) : η c i ω * η c i ω = 1 := by simp [η]

lemma δv0_add (n : ℕ) : δv n 0 + δv n 1 = 0 := by simp [δv, uVec]
lemma δv0_sub (n : ℕ) : δv n 0 - δv n 1 = 2 * (sPar * Cn n / Real.sqrt n) := by
  simp [δv, uVec]; ring

lemma VHat_eq (c : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    case1VHat (Ex c) n ω = Matrix.of fun _ _ => 1 - (asum c n ω / n) ^ 2 := by
  funext i j
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [case1VHat, matrixMean, outer, aggregateAverage, vecMean, Ex, Matrix.of_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply, Finset.sum_apply,
    Pi.add_apply, Lagg_apply, δv0_add, mul_zero, add_zero, ξ_sq, smul_eq_mul, sum_fin_ξ]
  simp only [outer, Pi.add_apply, Lagg_apply, δv0_add, mul_zero, add_zero, ξ_sq, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, sum_fin_ξ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp


@[simp] lemma Ex_microN (c : ℕ → Ω → Bool) (t : Fin 1) (n : ℕ) : (Ex c).microN t n = n := rfl
@[simp] lemma Ex_microObs (c : ℕ → Ω → Bool) (t : Fin 1) (i : ℕ) (ω : Ω) :
    (Ex c).microObs t i ω = fun _ => η c i ω := rfl

lemma VHatMicro_eq (c : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (t : Fin 1) (ω : Ω) :
    case1VHatMicro (Ex c) n t ω = Matrix.of fun _ _ => 1 - (bsum c n ω / n) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  show ((n:ℝ) / (n:ℝ)) • (matrixMean (fun i : Fin n ↦ outer (fun _ => η c i ω : Vec 1)
      (fun _ => η c i ω : Vec 1)) - outer (vecMean (fun i : Fin n => (fun _ => η c i ω : Vec 1)))
      (vecMean (fun i : Fin n => (fun _ => η c i ω : Vec 1)))) = _
  funext i j
  simp only [matrixMean, vecMean, Matrix.of_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [outer, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, η_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_fin_η]
  field_simp

lemma jac_agg (c : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) (x : Vec 2) :
    jacobian (fun g => (Ex c).aggregateMoment i g ω) x = Matrix.of fun _ _ => 4 := by
  show jacobian (fun g => (fun _ => ξ c i ω) + Lagg g) x = _
  rw [jacobian_affine]
  ext a j
  fin_cases j <;> simp [Pi.single_apply]

lemma GHat_eq (c : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    case1GHat (Ex c) n ω = Matrix.of fun _ _ => 4 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [case1GHat, matrixMean, jac_agg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext a j
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp

lemma MHat_eq (c : ℕ → Ω → Bool) (n : ℕ) (t : Fin 1) (ω : Ω) :
    case1MHat (Ex c) n t ω = Matrix.of fun _ j => uVec j := by
  funext i j
  simp only [case1MHat, Ex, jacobian_clm, Lmic_apply, Matrix.of_apply]
  fin_cases j <;> simp [uVec, Pi.single_apply]

lemma inv11 (a : ℝ) (ha : a ≠ 0) : (Matrix.of fun _ _ => a : Mat 1 1)⁻¹ = Matrix.of fun _ _ => a⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, ha]


@[simp] lemma Ex_γHat (c : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : (Ex c).γHat n ω = δv n := rfl

lemma HHat_eq (c : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (ω : Ω)
    (ha : 1 - (asum c n ω / n) ^ 2 ≠ 0) (hb : 1 - (bsum c n ω / n) ^ 2 ≠ 0) :
    case1HHat (Ex c) n ω = Matrix.of fun i j =>
      16 * (1 - (asum c n ω / n) ^ 2)⁻¹ + (1 - (bsum c n ω / n) ^ 2)⁻¹ * (uVec i * uVec j) := by
  simp only [case1HHat, GHat_eq c n hn, VHat_eq c n hn, VHatMicro_eq c n hn, MHat_eq,
    inv11 _ ha, inv11 _ hb]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma aggAvg_eq (c : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    aggregateAverage (Ex c) n (δv n) ω = fun _ => asum c n ω / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  funext k
  simp only [aggregateAverage, vecMean, Ex, Pi.smul_apply, Finset.sum_apply, Pi.add_apply,
    Lagg_apply, δv0_add, mul_zero, add_zero, smul_eq_mul, sum_fin_ξ]
  field_simp

lemma microBar_eq (c : ℕ → Ω → Bool) (n : ℕ) (t : Fin 1) (ω : Ω) :
    microBar (Ex c) n t ω = fun _ => bsum c n ω / n := by
  show vecMean (fun i : Fin n => (fun _ => η c i ω : Vec 1)) = _
  funext k
  simp only [vecMean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sum_fin_η]
  ring

lemma Score_eq (c : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (ω : Ω)
    (ha : 1 - (asum c n ω / n) ^ 2 ≠ 0) (hb : 1 - (bsum c n ω / n) ^ 2 ≠ 0) :
    case1Score (Ex c) n ω = fun i =>
      4 * (1 - (asum c n ω / n) ^ 2)⁻¹ * (asum c n ω / n) +
        uVec i * ((1 - (bsum c n ω / n) ^ 2)⁻¹ *
          (2 * (sPar * Cn n / Real.sqrt n) - bsum c n ω / n)) := by
  simp only [case1Score, GHat_eq c n hn, VHat_eq c n hn, VHatMicro_eq c n hn, MHat_eq,
    inv11 _ ha, inv11 _ hb, Ex_γHat, aggAvg_eq c n hn, microBar_eq]
  funext i
  have hm : (Ex c).microModel 0 (δv n) ω = fun _ => 2 * (sPar * Cn n / Real.sqrt n) := by
    funext k; show Lmic (δv n) k = _; rw [Lmic_apply, δv0_sub]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hm]
  ring

end UDCex

-- ===== part C =====


open Filter MeasureTheory ProbabilityTheory UnstructuredDemand
open scoped Topology ENNReal

namespace UDCex

lemma quadForm_single {d : ℕ} (S : Mat d d) (k : Fin d) :
    quadForm S (Pi.single k 1) = S k k := by
  simp [quadForm, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- algebra of the inverse square root of `[[P+Q, P-Q],[P-Q, P+Q]]` applied to `p + q u`. -/
lemma invSqrt_apply_sq (P Q p q : ℝ) (R : Mat 2 2)
    (hR : IsMatrixInvSqrt (Matrix.of fun i j => P + Q * (uVec i * uVec j)) R) :
    let y := R.mulVec (fun i => p + uVec i * q)
    2 * P * (y 0 + y 1) ^ 2 = 4 * p ^ 2 ∧ 2 * Q * (y 0 - y 1) ^ 2 = 4 * q ^ 2 := by
  intro y
  obtain ⟨S, ⟨⟨hherm, hpos⟩, hSS⟩, hRS, hSR⟩ := hR
  have hsym : S 1 0 = S 0 1 := by
    have := hherm.apply 0 1; simpa using this
  have h00 : 0 < S 0 0 := by
    have := hpos (Pi.single 0 1) (by simp); rwa [quadForm_single] at this
  have h11 : 0 < S 1 1 := by
    have := hpos (Pi.single 1 1) (by simp); rwa [quadForm_single] at this
  have e00 := congrFun (congrFun hSS 0) 0
  have e01 := congrFun (congrFun hSS 0) 1
  have e11 := congrFun (congrFun hSS 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, uVec, hsym] at e00 e01 e11
  have hs13 : S 0 0 = S 1 1 := by nlinarith
  have hy : S.mulVec y = fun i => p + uVec i * q := by
    simp only [y, Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
  have y0 := congrFun hy 0
  have y1 := congrFun hy 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, uVec, hsym] at y0 y1
  have hp2 : (S 0 0 + S 0 1) ^ 2 = 2 * P := by nlinarith
  have hq2 : (S 0 0 - S 0 1) ^ 2 = 2 * Q := by nlinarith
  have hsum : (S 0 0 + S 0 1) * (y 0 + y 1) = 2 * p := by rw [hs13] at y0 ⊢; nlinarith
  have hdif : (S 0 0 - S 0 1) * (y 0 - y 1) = 2 * q := by rw [hs13] at y0 ⊢; nlinarith
  constructor
  · rw [← hp2]
    calc (S 0 0 + S 0 1) ^ 2 * (y 0 + y 1) ^ 2 = ((S 0 0 + S 0 1) * (y 0 + y 1)) ^ 2 := by ring
      _ = 4 * p ^ 2 := by rw [hsum]; ring
  · rw [← hq2]
    calc (S 0 0 - S 0 1) ^ 2 * (y 0 - y 1) ^ 2 = ((S 0 0 - S 0 1) * (y 0 - y 1)) ^ 2 := by ring
      _ = 4 * q ^ 2 := by rw [hdif]; ring


lemma abs_le_of_sq_le {u k : ℝ} (hk : 0 ≤ k) (h : u ^ 2 ≤ k ^ 2) : |u| ≤ k :=
  abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma num_bound (t C A B α β y0 y1 : ℝ) (ht : 1 ≤ t) (hC : C ^ 2 = t) (hC0 : 0 ≤ C)
    (hA : A ^ 2 * t ≤ 1 / 10000) (hB : B ^ 2 * t ≤ 1 / 10000)
    (hα : α = (1 - A ^ 2)⁻¹) (hβ : β = (1 - B ^ 2)⁻¹)
    (h1 : 2 * (16 * α) * (y0 + y1) ^ 2 = 4 * (4 * α * A) ^ 2)
    (h2 : 2 * β * (y0 - y1) ^ 2 = 4 * (β * (2 * (3 / 5 * C / t) - B)) ^ 2) :
    |t * y0| ≤ C ∧ |t * y1| ≤ C := by
  have ht0 : 0 < t := by linarith
  have hA2 : A ^ 2 ≤ 1 / 10000 := by nlinarith [sq_nonneg A]
  have hB2 : B ^ 2 ≤ 1 / 10000 := by nlinarith [sq_nonneg B]
  have hαpos : 0 < α := by rw [hα]; apply inv_pos.mpr; linarith
  have hβpos : 0 < β := by rw [hβ]; apply inv_pos.mpr; linarith
  have hαle : α ≤ 10000 / 9999 := by
    rw [hα]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have hβle : β ≤ 10000 / 9999 := by
    rw [hβ]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  -- (y0+y1)^2 = 2 α A^2
  have e1 : (y0 + y1) ^ 2 = 2 * α * A ^ 2 := by
    have : 32 * α * ((y0 + y1) ^ 2 - 2 * α * A ^ 2) = 0 := by nlinarith
    have h32 : 32 * α ≠ 0 := by positivity
    have := (mul_eq_zero.mp this).resolve_left h32
    linarith
  have e2 : (y0 - y1) ^ 2 = 2 * β * (2 * (3 / 5 * C / t) - B) ^ 2 := by
    have : 2 * β * ((y0 - y1) ^ 2 - 2 * β * (2 * (3 / 5 * C / t) - B) ^ 2) = 0 := by nlinarith
    have h2b : 2 * β ≠ 0 := by positivity
    have := (mul_eq_zero.mp this).resolve_left h2b
    linarith
  -- u = t(y0+y1)
  have hu : (t * (y0 + y1)) ^ 2 ≤ (3 / 200 * C) ^ 2 := by
    have : (t * (y0 + y1)) ^ 2 = 2 * α * t * (A ^ 2 * t) := by rw [mul_pow, e1]; ring
    rw [this]
    have hαt : 2 * α * t * (A ^ 2 * t) ≤ 2 * (10000 / 9999) * t * (1 / 10000) := by
      apply mul_le_mul _ hA (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ ht0.le; linarith
    refine hαt.trans ?_
    rw [mul_pow, hC]; linarith
  have htB : (t * B) ^ 2 ≤ (C / 100) ^ 2 := by
    have : (t * B) ^ 2 = t * (B ^ 2 * t) := by ring
    rw [this, div_pow, hC]
    have := mul_le_mul_of_nonneg_left hB ht0.le
    linarith
  have htB' : |t * B| ≤ C / 100 := abs_le_of_sq_le (by positivity) htB
  have hte : t * (2 * (3 / 5 * C / t) - B) = 6 / 5 * C - t * B := by
    field_simp; ring
  have hte' : |t * (2 * (3 / 5 * C / t) - B)| ≤ 121 / 100 * C := by
    rw [hte]
    calc |6 / 5 * C - t * B| ≤ |6 / 5 * C| + |t * B| := abs_sub _ _
      _ ≤ 6 / 5 * C + C / 100 := by rw [abs_of_nonneg (by positivity)]; linarith
      _ = 121 / 100 * C := by ring
  have hv : (t * (y0 - y1)) ^ 2 ≤ (172 / 100 * C) ^ 2 := by
    have : (t * (y0 - y1)) ^ 2 = 2 * β * (t * (2 * (3 / 5 * C / t) - B)) ^ 2 := by
      rw [mul_pow, e2, mul_pow]; ring
    rw [this]
    have hsq : (t * (2 * (3 / 5 * C / t) - B)) ^ 2 ≤ (121 / 100 * C) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hte' 2
    have : 2 * β * (t * (2 * (3 / 5 * C / t) - B)) ^ 2 ≤ 2 * (10000 / 9999) * (121 / 100 * C) ^ 2 :=
      mul_le_mul (by linarith) hsq (sq_nonneg _) (by norm_num)
    refine this.trans ?_
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    have : 2 * (10000 / 9999) * (121 / 100 * C) ^ 2 = (2 * (10000 / 9999) * (121 / 100) ^ 2) * C ^ 2 := by ring
    rw [this, mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) hC2
  have hu' := abs_le_of_sq_le (by positivity) hu
  have hv' := abs_le_of_sq_le (by positivity) hv
  have hy0 : t * y0 = (t * (y0 + y1) + t * (y0 - y1)) / 2 := by ring
  have hy1 : t * y1 = (t * (y0 + y1) - t * (y0 - y1)) / 2 := by ring
  constructor
  · rw [hy0, abs_div, abs_two]
    have := abs_add_le (t * (y0 + y1)) (t * (y0 - y1))
    rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [hy1, abs_div, abs_two]
    have := abs_sub (t * (y0 + y1)) (t * (y0 - y1))
    rw [div_le_iff₀ (by norm_num)]; linarith


lemma Cn_sq (n : ℕ) : Cn n ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma Cn_nonneg (n : ℕ) : 0 ≤ Cn n := Real.sqrt_nonneg _

variable {Ω : Type*} [MeasurableSpace Ω]

lemma LM1_le (c : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (ω : Ω)
    (hA : (asum c n ω / n) ^ 2 * Real.sqrt n ≤ 1 / 10000)
    (hB : (bsum c n ω / n) ^ 2 * Real.sqrt n ≤ 1 / 10000) :
    case1LM1 (Ex c) n ω ≤ Cn n ^ 2 := by
  have ht : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by simpa using hn)
  have hA2 : (asum c n ω / n) ^ 2 ≤ 1 / 10000 := by nlinarith [sq_nonneg (asum c n ω / n)]
  have hB2 : (bsum c n ω / n) ^ 2 ≤ 1 / 10000 := by nlinarith [sq_nonneg (bsum c n ω / n)]
  have ha : 1 - (asum c n ω / n) ^ 2 ≠ 0 := by linarith
  have hb : 1 - (bsum c n ω / n) ^ 2 ≠ 0 := by linarith
  unfold case1LM1
  rw [HHat_eq c n hn ω ha hb, Score_eq c n hn ω ha hb]
  unfold matrixInvSqrt
  split_ifs with h
  · have hR := Classical.choose_spec h
    obtain ⟨h1, h2⟩ := invSqrt_apply_sq _ _ _ _ _ hR
    set y := (Classical.choose h).mulVec _ with hy
    have hnb := num_bound (Real.sqrt n) (Cn n) (asum c n ω / n) (bsum c n ω / n) _ _ (y 0) (y 1)
      ht (Cn_sq n) (Cn_nonneg n) hA hB rfl rfl h1 (by simpa [sPar] using h2)
    have hnorm : ‖Real.sqrt n • y‖ ≤ Cn n := by
      refine (pi_norm_le_iff_of_nonneg (Cn_nonneg n)).mpr ?_
      intro i; fin_cases i
      · simpa [Real.norm_eq_abs] using hnb.1
      · simpa [Real.norm_eq_abs] using hnb.2
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  · simp; positivity

end UDCex

-- ===== part D =====


open Filter MeasureTheory ProbabilityTheory UnstructuredDemand
open scoped Topology ENNReal

namespace UDCex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {c : ℕ → Ω → Bool}

lemma norm_vec2 (v : Vec 2) : ‖v‖ = max |v 0| |v 1| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr ?_
    intro i; fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  · have h0 := norm_le_pi_norm v 0
    have h1 := norm_le_pi_norm v 1
    rw [Real.norm_eq_abs] at h0 h1
    exact max_le h0 h1

lemma aggMean_eq (hc : FairCoins μ c) : case1AggregateMean (Ex c) μ = 0 := by
  funext j
  simp only [case1AggregateMean, Ex, Pi.add_apply, map_zero, Pi.zero_apply, add_zero]
  exact integral_sg hc (2 * 0)

lemma V_eq (hc : FairCoins μ c) : case1V (Ex c) μ = Matrix.of fun _ _ => 1 := by
  ext i j
  simp only [case1V, aggMean_eq hc, Pi.zero_apply, sub_zero, Matrix.of_apply]
  simp only [Ex, Pi.add_apply, map_zero, Pi.zero_apply, add_zero, ξ_sq]
  simp

lemma G_eq : case1G (Ex c) μ = Matrix.of fun _ _ => 4 := by
  ext i j
  simp only [case1G, jac_agg, Matrix.of_apply]
  simp

lemma M_eq (t : Fin 1) (ω : Ω) : case1M (Ex c) t ω = Matrix.of fun _ j => uVec j := by
  simp only [case1M]
  show jacobian (fun g => Lmic g) 0 = _
  rw [jacobian_clm]
  ext i j
  fin_cases j <;> simp [uVec, Pi.single_apply]

lemma one11 : (1 : Mat 1 1) = Matrix.of fun _ _ => 1 := by
  ext i j; fin_cases i; fin_cases j; simp

lemma H_eq (hc : FairCoins μ c) (ω : Ω) :
    case1H (Ex c) μ ω = Matrix.of fun i j => 16 + uVec i * uVec j := by
  have hr : ((Ex c).r 0 • (Ex c).microCov 0 ω) = Matrix.of fun _ _ => (1:ℝ) := by
    show (1:ℝ) • (1 : Mat 1 1) = _; rw [one_smul, one11]
  simp only [case1H, G_eq, V_eq hc, M_eq, inv11 _ one_ne_zero, Fin.sum_univ_one]
  rw [hr, inv11 _ one_ne_zero]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma minEig_H_ge (ω : Ω) (hc : FairCoins μ c) : 7 / 2 ≤ minEigenvalue (case1H (Ex c) μ ω) := by
  rw [H_eq hc]
  unfold minEigenvalue
  apply le_csInf
  · refine ⟨_, Pi.single 0 1, ?_, rfl⟩
    rw [show (Pi.single 0 1 : Vec 2) = ![1, 0] by ext i; fin_cases i <;> simp]
    rw [norm_vec2]; simp
  · rintro r ⟨y, hy, rfl⟩
    have hq : quadForm (Matrix.of fun i j => 16 + uVec i * uVec j) y =
        17 * y 0 ^ 2 + 30 * y 0 * y 1 + 17 * y 1 ^ 2 := by
      simp [quadForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, uVec]; ring
    rw [hq]
    have h0 := norm_le_pi_norm y 0
    have h1 := norm_le_pi_norm y 1
    rw [hy, Real.norm_eq_abs] at h0 h1
    by_contra hlt
    push Not at hlt
    have hb0 : |y 0| < 1 := by
      by_contra h; push Not at h
      have : y 0 ^ 2 = 1 := by
        have := le_antisymm h0 h; rw [← sq_abs, this]; norm_num
      nlinarith [sq_nonneg (y 1 + 15 / 17 * y 0)]
    have hb1 : |y 1| < 1 := by
      by_contra h; push Not at h
      have : y 1 ^ 2 = 1 := by
        have := le_antisymm h1 h; rw [← sq_abs, this]; norm_num
      nlinarith [sq_nonneg (y 0 + 15 / 17 * y 1)]
    have : ‖y‖ < 1 := by
      have hne : ‖y‖ ≤ max |y 0| |y 1| := by
        refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr ?_
        intro i; fin_cases i
        · simp [Real.norm_eq_abs]
        · simp [Real.norm_eq_abs]
      exact lt_of_le_of_lt hne (max_lt hb0 hb1)
    linarith

end UDCex

-- ===== part E =====


open Filter MeasureTheory ProbabilityTheory UnstructuredDemand
open scoped Topology ENNReal

namespace UDCex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {c : ℕ → Ω → Bool}

/-- embed a real number as a `Vec 1` -/
def v1 (x : ℝ) : Vec 1 := fun _ => x
lemma measurable_v1 : Measurable v1 := measurable_pi_lambda _ (fun _ => measurable_id)

lemma measurable_ξv (hc : FairCoins μ c) (i : ℕ) : Measurable (fun ω => v1 (ξ c i ω)) :=
  measurable_v1.comp (measurable_sg.comp (hc.1 _))
lemma measurable_ηv (hc : FairCoins μ c) (i : ℕ) : Measurable (fun ω => v1 (η c i ω)) :=
  measurable_v1.comp (measurable_sg.comp (hc.1 _))

lemma market_structure (hc : FairCoins μ c) : Case1MarketStructure (Ex c) μ := by
  refine ⟨fun t => measurable_ξv hc t, ?_, ?_, ?_⟩
  · have h1 : iIndepFun (fun i => c (2 * i)) μ :=
      hc.2.1.precomp (g := fun i => 2 * i) (fun a b h => by simpa using h)
    exact h1.comp (fun _ b => v1 (sg b)) (fun _ => measurable_v1.comp measurable_sg)
  · intro t
    refine ⟨(measurable_ξv hc 0).aemeasurable, (measurable_ξv hc t).aemeasurable, ?_⟩
    have e : ∀ k, μ.map (fun ω => v1 (sg (c k ω))) =
        ((PMF.uniformOfFintype Bool).toMeasure).map (fun b => v1 (sg b)) := by
      intro k
      rw [← hc.2.2 k, Measure.map_map (f := c k) (g := fun b => v1 (sg b))
        (measurable_v1.comp measurable_sg) (hc.1 k)]
      rfl
    exact (e (2 * 0)).trans (e (2 * t)).symm
  · refine ⟨fun _ _ => 0, fun g x => v1 (x 0) + Lagg g, fun g _ => ⟨measurable_const, ?_⟩, ?_⟩
    · exact (measurable_v1.comp (measurable_pi_apply 0)).add_const _
    · intro t g w; exact ⟨rfl, rfl⟩

lemma iIndep_coins (hc : FairCoins μ c) :
    iIndep (fun k => MeasurableSpace.comap (c k) inferInstance) μ :=
  (iIndepFun_iff_iIndep _ c μ).mp hc.2.1

lemma comap_v1sg_le (hc : FairCoins μ c) (k : ℕ) :
    MeasurableSpace.comap (fun ω => v1 (sg (c k ω))) inferInstance ≤
      MeasurableSpace.comap (c k) inferInstance := by
  have : (fun ω => v1 (sg (c k ω))) = (fun b => v1 (sg b)) ∘ c k := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_v1.comp measurable_sg).comap_le

lemma cross_indep (hc : FairCoins μ c) :
    Indep ((Ex c).conditioning ⊔
        ⨆ p : Fin 1 × ℕ, MeasurableSpace.comap ((Ex c).microObs p.1 p.2) inferInstance)
      (⨆ s : ℕ, MeasurableSpace.comap ((Ex c).marketState (1 + s)) inferInstance) μ := by
  have hdisj : Disjoint {k : ℕ | Odd k} {k : ℕ | Even k} := by
    rw [Set.disjoint_left]; intro k h1 h2; exact (Nat.not_even_iff_odd.mpr h1) h2
  have H := indep_iSup_of_disjoint (fun k => (hc.1 k).comap_le) (iIndep_coins hc) hdisj
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left H ?_) ?_
  · rw [Ex_conditioning]
    refine sup_le bot_le (iSup_le fun p => ?_)
    refine le_trans (comap_v1sg_le hc (2 * p.2 + 1)) ?_
    exact le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | Odd k}) =>
      MeasurableSpace.comap (c k) inferInstance) (2 * p.2 + 1) (by simp)
  · refine iSup_le fun s => ?_
    refine le_trans (comap_v1sg_le hc (2 * (1 + s))) ?_
    exact le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | Even k}) =>
      MeasurableSpace.comap (c k) inferInstance) (2 * (1 + s)) (by simp)


lemma micro_iIndep (hc : FairCoins μ c) :
    iIndepFun (fun p : Fin 1 × ℕ => (Ex c).microObs p.1 p.2) μ := by
  have h1 : iIndepFun (fun p : Fin 1 × ℕ => c (2 * p.2 + 1)) μ :=
    hc.2.1.precomp (g := fun p : Fin 1 × ℕ => 2 * p.2 + 1) (by
      intro a b h
      have : a.2 = b.2 := by simpa using h
      exact Prod.ext (Subsingleton.elim _ _) this)
  exact h1.comp (fun _ b => v1 (sg b)) (fun _ => measurable_v1.comp measurable_sg)

lemma cond_indep (hc : FairCoins μ c) :
    ConditionallyIndependentGiven μ (Ex c).conditioning
      (fun p : Fin 1 × ℕ ↦ (Ex c).microObs p.1 p.2) := by
  rw [Ex_conditioning]
  refine ⟨bot_le, fun s B hB => ?_⟩
  simp only [condExp_bot]
  refine Filter.Eventually.of_forall (fun ω => ?_)
  have hmeas : ∀ p : Fin 1 × ℕ, Measurable ((Ex c).microObs p.1 p.2) :=
    fun p => measurable_ηv hc p.2
  have hset : {ω | ∀ i ∈ s, (Ex c).microObs i.1 i.2 ω ∈ B i} =
      ⋂ i ∈ s, (Ex c).microObs i.1 i.2 ⁻¹' B i := by ext; simp
  have hS : MeasurableSet {ω | ∀ i ∈ s, (Ex c).microObs i.1 i.2 ω ∈ B i} := by
    rw [hset]; exact Finset.measurableSet_biInter _ (fun i hi => hmeas i (hB i hi))
  show ∫ x, Set.indicator _ (fun _ => (1:ℝ)) x ∂μ = ∏ i ∈ s, ∫ x, Set.indicator _ (fun _ => (1:ℝ)) x ∂μ
  rw [integral_indicator_const (1:ℝ) hS, smul_eq_mul, mul_one]
  have hprod : ∀ i ∈ s, ∫ ω, Set.indicator {ω' | (Ex c).microObs i.1 i.2 ω' ∈ B i}
      (fun _ => (1:ℝ)) ω ∂μ = μ.real ((Ex c).microObs i.1 i.2 ⁻¹' B i) := by
    intro i hi
    have hm : MeasurableSet {ω' | (Ex c).microObs i.1 i.2 ω' ∈ B i} := hmeas i (hB i hi)
    rw [integral_indicator_const (1:ℝ) hm, smul_eq_mul, mul_one]; rfl
  rw [Finset.prod_congr rfl hprod, hset]
  have := (micro_iIndep hc).measure_inter_preimage_eq_mul s (sets := B) (fun i hi => hB i hi)
  simp only [measureReal_def, this, ENNReal.toReal_prod]


lemma c2env_affine {ι : Type*} {q : ℕ} (f : ι → Ω → Vec 2 → Vec q) (b : ι → Ω → Vec q)
    (L : Vec 2 →L[ℝ] Vec q) (hf : ∀ i ω g, f i ω g = b i ω + L g) (hb : ∀ i ω, ‖b i ω‖ ≤ 1)
    (hL : ‖L‖ ≤ 8) (p : ℝ) : C2Envelope μ (Metric.ball 0 1) f p := by
  refine ⟨fun _ _ => 10, fun i => ⟨integrable_const _, Filter.Eventually.of_forall fun ω => ?_⟩⟩
  have hfe : f i ω = fun g => b i ω + L g := funext (hf i ω)
  rw [hfe]
  have hd : fderiv ℝ (fun g => b i ω + L g) = fun _ => L :=
    funext fun y => (L.hasFDerivAt.const_add _).fderiv
  refine ⟨by norm_num, (contDiff_const.add L.contDiff).contDiffOn, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have hx' : ‖x‖ < 1 := by simpa using hx
    calc ‖b i ω + L x‖ ≤ ‖b i ω‖ + ‖L x‖ := norm_add_le _ _
      _ ≤ 1 + ‖L‖ * ‖x‖ := add_le_add (hb i ω) (L.le_opNorm x)
      _ ≤ 1 + 8 * 1 := by gcongr
      _ ≤ 10 := by norm_num
  · rw [hd]; linarith
  · rw [hd, fderiv_const_apply]
    rw [norm_zero (E := Vec 2 →L[ℝ] Vec 2 →L[ℝ] Vec q)]; norm_num

lemma norm_Lagg : ‖Lagg‖ ≤ 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun g => ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k => ?_)
  rw [Lagg_apply, Real.norm_eq_abs]
  have h0 := norm_le_pi_norm g 0
  have h1 := norm_le_pi_norm g 1
  rw [Real.norm_eq_abs] at h0 h1
  calc |4 * (g 0 + g 1)| = 4 * |g 0 + g 1| := by rw [abs_mul]; norm_num
    _ ≤ 4 * (|g 0| + |g 1|) := by gcongr; exact abs_add_le _ _
    _ ≤ 8 * ‖g‖ := by linarith

lemma norm_Lmic : ‖Lmic‖ ≤ 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun g => ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k => ?_)
  rw [Lmic_apply, Real.norm_eq_abs]
  have h0 := norm_le_pi_norm g 0
  have h1 := norm_le_pi_norm g 1
  rw [Real.norm_eq_abs] at h0 h1
  calc |g 0 - g 1| ≤ |g 0| + |g 1| := abs_sub _ _
    _ ≤ 8 * ‖g‖ := by linarith [norm_nonneg g]

lemma norm_v1 (x : ℝ) : ‖v1 x‖ = |x| := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (abs_nonneg x)).mpr (fun _ => by simp [v1])
  · have := norm_le_pi_norm (v1 x) 0; simpa [v1] using this

lemma envelopes : ∃ N : Set (Vec 2), IsOpen N ∧ (Ex c).γ0 ∈ N ∧ N ⊆ (Ex c).Γ ∧
    C2Envelope μ N (fun t w g ↦ fun _ : Fin 1 ↦ (Ex c).marketK t g w) 4 ∧
    C2Envelope μ N (fun t w g ↦ (Ex c).aggregateMoment t g w) 4 ∧
    C2Envelope μ N (fun t w g ↦ (Ex c).microModel t g w) 4 := by
  refine ⟨Metric.ball 0 1, Metric.isOpen_ball, by simp [Ex], Set.subset_univ _, ?_, ?_, ?_⟩
  · refine c2env_affine _ (fun _ _ => 0) 0 (fun i ω g => ?_) (fun _ _ => by simp) (by simp) 4
    funext k; simp [Ex]
  · refine c2env_affine _ (fun i ω => v1 (ξ c i ω)) Lagg (fun i ω g => rfl) (fun i ω => ?_)
      norm_Lagg 4
    rw [norm_v1]; simp [ξ, abs_sg]
  · refine c2env_affine _ (fun _ _ => 0) Lmic (fun i ω g => by simp [Ex]) (fun _ _ => by simp)
      norm_Lmic 4


lemma vec1_eq (y : Vec 1) : y = v1 (y 0) := by funext k; fin_cases k; rfl

lemma minEig_one11_ge : 1 ≤ minEigenvalue (1 : Mat 1 1) := by
  unfold minEigenvalue
  apply le_csInf
  · exact ⟨_, v1 1, by rw [norm_v1]; norm_num, rfl⟩
  · rintro r ⟨y, hy, rfl⟩
    rw [vec1_eq y, norm_v1] at hy
    have : quadForm (1 : Mat 1 1) y = y 0 ^ 2 := by
      simp [quadForm, Matrix.mulVec, dotProduct]; ring
    rw [this, ← sq_abs, hy]; norm_num

lemma assumption1 (hc : FairCoins μ c) : Case1Assumption1 (Ex c) μ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial, isOpen_univ, convex_univ,
    market_structure hc, aggMean_eq hc, ⟨0, χ, measurable_const, rfl⟩,
    fun t i => measurable_ηv hc i, cond_indep hc, cross_indep hc,
    fun t g _ => measurable_const, fun t j k => measurable_const, ?_, envelopes, ?_, ?_, ?_, ?_⟩
  · -- conditional mean
    intro t i A hA j
    rw [Ex_conditioning] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ]
      show ∫ w, sg (c (2 * i + 1) w) ∂μ = ∫ w, Lmic 0 j ∂μ
      rw [integral_sg hc (2 * i + 1)]; simp
  · -- conditional moment bound
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    rw [Ex_conditioning]
    refine ⟨bot_le, fun p A _ => ?_⟩
    have hf : (fun ω => Real.rpow ‖(Ex c).microObs p.1 p.2 ω‖ (2 + 1)) = fun _ => (1:ℝ) := by
      funext ω
      show Real.rpow ‖v1 (η c p.2 ω)‖ (2 + 1) = 1
      rw [norm_v1]; simp [η, abs_sg]
    simp only [] at hf ⊢
    rw [hf]
    refine ⟨integrableOn_const (by simp), ?_⟩
    rw [setIntegral_const]; simp
  · -- conditional covariance
    intro t i A _ j k
    congr 1
    funext w
    have hj : j = 0 := Subsingleton.elim _ _
    have hk : k = 0 := Subsingleton.elim _ _
    subst hj hk
    show (η c i w - Lmic 0 0) * (η c i w - Lmic 0 0) = (1 : Mat 1 1) 0 0
    simp
  · -- positive definiteness of V
    rw [V_eq hc]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; simp
    · have hx0 : x 0 ≠ 0 := by
        intro h; apply hx; rw [vec1_eq x, h]; rfl
      have : quadForm (Matrix.of fun _ _ => (1:ℝ) : Mat 1 1) x = x 0 ^ 2 := by
        simp [quadForm, Matrix.mulVec, dotProduct]; ring
      rw [this]; positivity
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun ω => ⟨fun t => ?_, ?_⟩, fun t => ⟨one_pos, ?_⟩⟩
    · exact minEig_one11_ge
    · exact le_trans (by norm_num) (minEig_H_ge ω hc)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      show (1:ℝ) = (n:ℝ) / (n:ℝ)
      rw [div_self]; positivity

end UDCex

-- ===== part F =====


open Filter MeasureTheory ProbabilityTheory UnstructuredDemand
open scoped Topology ENNReal

namespace UDCex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {c : ℕ → Ω → Bool}

lemma tendsto_Cn : Tendsto Cn atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma Cn_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Cn n := by
  unfold Cn; apply Real.sqrt_pos.mpr; apply Real.sqrt_pos.mpr; exact_mod_cast hn

lemma Cn_div (n : ℕ) (hn : 1 ≤ n) : Cn n / Real.sqrt n = (Cn n)⁻¹ := by
  have h := Cn_sq n
  have hp := Cn_pos n hn
  rw [← h]; field_simp

lemma tendsto_δv : Tendsto δv atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => sPar * Cn n / Real.sqrt n) atTop (𝓝 0) := by
    have : Tendsto (fun n => sPar * (Cn n)⁻¹) atTop (𝓝 (sPar * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_Cn).const_mul sPar
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [mul_div_assoc, Cn_div n hn]
  have := h1.smul_const uVec
  rw [zero_smul] at this
  exact this

lemma hγ_ex : StochLittleO μ (fun n w ↦ (Ex c).γHat n w - (Ex c).γ0) (fun _ ↦ 1) := by
  have hfun : (fun n (ω : Ω) => ((fun _ : ℕ => (1:ℝ)) n)⁻¹ •
      ((Ex c).γHat n ω - (Ex c).γ0)) = fun n _ => δv n := by
    funext n ω; simp only [inv_one, one_smul, Ex_γHat]; exact sub_zero _
  unfold StochLittleO
  rw [hfun]
  exact tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => tendsto_δv)

lemma norm_uVec : ‖uVec‖ = 1 := by
  rw [norm_vec2]; simp [uVec]

lemma norm_x (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    ‖(Real.sqrt n) • ((Ex c).γHat n ω - (Ex c).γ0)‖ = 3 / 5 * Cn n := by
  have h0 : (Ex c).γ0 = 0 := rfl
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [h0, sub_zero, Ex_γHat, δv, smul_smul, norm_smul, norm_uVec, mul_one, Real.norm_eq_abs]
  rw [show Real.sqrt n * (sPar * Cn n / Real.sqrt n) = sPar * Cn n by field_simp]
  rw [abs_of_nonneg (by unfold sPar; have := Cn_nonneg n; positivity)]
  rfl

lemma bound_lt (n : ℕ) (hn : 1 ≤ n) (m : ℝ) (hm : 7 / 2 ≤ m) :
    (1 + 2 * (1 / 1000)) * Cn n / Real.sqrt m < 3 / 5 * Cn n := by
  have hC := Cn_pos n hn
  have hsq : (187 / 100 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsp : 0 < Real.sqrt m := by linarith
  rw [div_lt_iff₀ hsp]
  nlinarith


def good (c : ℕ → Ω → Bool) (n : ℕ) : Set Ω :=
  {ω | (asum c n ω / n) ^ 2 * Real.sqrt n ≤ 1 / 10000 ∧
    (bsum c n ω / n) ^ 2 * Real.sqrt n ≤ 1 / 10000}

lemma bad_of (a : ℝ) (n : ℕ) (hn : 1 ≤ n) (h : ¬ (a / n) ^ 2 * Real.sqrt n ≤ 1 / 10000) :
    n * Real.sqrt n / 10000 ≤ a ^ 2 := by
  push Not at h
  set t := Real.sqrt n with ht
  have htp : 0 < t := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hnt : (n : ℝ) = t ^ 2 := by rw [ht, Real.sq_sqrt (by positivity)]
  rw [hnt] at h ⊢
  rw [div_pow, ← pow_mul] at h
  have : a ^ 2 / t ^ (2 * 2) * t = a ^ 2 / t ^ 3 := by field_simp
  rw [this, lt_div_iff₀ (by positivity)] at h
  nlinarith

lemma good_prob (hc : FairCoins μ c) (n : ℕ) (hn : 1600000000 ≤ n) :
    1 / 2 ≤ μ.real (good c n) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  set t := Real.sqrt n with ht
  have htge : 40000 ≤ t := by
    rw [ht, Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have htp : 0 < t := by linarith
  have hnt : (n : ℝ) = t ^ 2 := by rw [ht, Real.sq_sqrt (by positivity)]
  have hthr : 0 < (n : ℝ) * t / 10000 := by positivity
  set bad1 := {ω | (n : ℝ) * t / 10000 ≤ (∑ i ∈ Finset.range n, sg (c (2 * i) ω)) ^ 2}
  set bad2 := {ω | (n : ℝ) * t / 10000 ≤ (∑ i ∈ Finset.range n, sg (c (2 * i + 1) ω)) ^ 2}
  have hb1 : μ.real bad1 ≤ 1 / 4 := by
    refine (meas_sum_sq_ge hc (fun i => 2 * i) (fun a b h => by simpa using h) n _ hthr).trans ?_
    rw [div_le_iff₀ hthr, hnt]; nlinarith
  have hb2 : μ.real bad2 ≤ 1 / 4 := by
    refine (meas_sum_sq_ge hc (fun i => 2 * i + 1) (fun a b h => by simpa using h) n _ hthr).trans ?_
    rw [div_le_iff₀ hthr, hnt]; nlinarith
  have hsub : (good c n)ᶜ ⊆ bad1 ∪ bad2 := by
    intro ω hω
    simp only [good, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hω
    rcases hω with h | h
    · left; exact bad_of _ n hn1 h
    · right; exact bad_of _ n hn1 h
  have h1 : μ.real (Set.univ : Set Ω) ≤ μ.real (good c n) + μ.real (good c n)ᶜ := by
    rw [← Set.union_compl_self (good c n)]; exact measureReal_union_le _ _
  have h2 : μ.real (good c n)ᶜ ≤ μ.real bad1 + μ.real bad2 :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hu : μ.real (Set.univ : Set Ω) = 1 := by simp [measureReal_def]
  rw [hu] at h1
  linarith

theorem clause2_fails (hc : FairCoins μ c) :
    ¬ WithProbabilityOne μ (fun n w ↦ case1LM1 (Ex c) n w ≤ (Cn n) ^ 2 →
        ‖(Real.sqrt n) • ((Ex c).γHat n w - (Ex c).γ0)‖ ≤
          (1 + 2 * (1 / 1000)) * Cn n / Real.sqrt (minEigenvalue (case1H (Ex c) μ w))) := by
  intro h
  unfold WithProbabilityOne at h
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hreal
  have ev1 := hreal.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  obtain ⟨n, hlt, hn⟩ := (ev1.and (Filter.eventually_ge_atTop 1600000000)).exists
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hsub : good c n ⊆ {ω | ¬ (case1LM1 (Ex c) n ω ≤ (Cn n) ^ 2 →
        ‖(Real.sqrt n) • ((Ex c).γHat n ω - (Ex c).γ0)‖ ≤
          (1 + 2 * (1 / 1000)) * Cn n / Real.sqrt (minEigenvalue (case1H (Ex c) μ ω)))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, _root_.not_imp, _root_.not_le]
    refine ⟨LM1_le c n hn1 ω hω.1 hω.2, ?_⟩
    rw [norm_x n hn1 ω]
    exact bound_lt n hn1 _ (minEig_H_ge ω hc)
  have := (good_prob hc n hn).trans (measureReal_mono hsub)
  simp only [Function.comp_apply] at hlt
  rw [measureReal_def] at this
  linarith

end UDCex

-- ===== part G =====


open Filter MeasureTheory ProbabilityTheory UnstructuredDemand
open scoped Topology ENNReal

namespace UDCex

universe u

noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

noncomputable def P0 : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
instance : IsProbabilityMeasure P0 := by unfold P0; infer_instance

noncomputable def μU : Measure (ULift.{u} (ℕ → Bool)) := P0.map ULift.up

instance : IsProbabilityMeasure μU.{u} := by
  unfold μU; exact Measure.isProbabilityMeasure_map measurable_up.aemeasurable

def cU (k : ℕ) (ω : ULift.{u} (ℕ → Bool)) : Bool := ω.down k

lemma fair_ulift : FairCoins μU.{u} cU.{u} := by
  have hm : ∀ k, Measurable (cU.{u} k) := fun k => (measurable_pi_apply k).comp measurable_down
  have hind0 : iIndepFun (fun k (ω : ℕ → Bool) => ω k) P0 := by
    have := iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ (b : Bool) => b)
      (fun _ => measurable_id)
    exact this
  refine ⟨hm, ?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hmeasI : MeasurableSet (⋂ i ∈ S, cU.{u} i ⁻¹' sets i) :=
      Finset.measurableSet_biInter _ (fun i hi => hm i (hsets i hi))
    unfold μU
    rw [Measure.map_apply measurable_up hmeasI]
    have e1 : ULift.up ⁻¹' (⋂ i ∈ S, cU.{u} i ⁻¹' sets i) = ⋂ i ∈ S, (fun ω : ℕ → Bool => ω i) ⁻¹' sets i := by
      ext ω; simp [cU]
    rw [e1, hind0.measure_inter_preimage_eq_mul S hsets]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Measure.map_apply measurable_up (hm i (hsets i hi))]
    rfl
  · intro k
    unfold μU
    rw [Measure.map_map (hm k) measurable_up]
    have : cU.{u} k ∘ ULift.up = fun ω : ℕ → Bool => ω k := rfl
    rw [this]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) k).map_eq

end UDCex

open UDCex in
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)),
    ∀ C : ℕ → ℝ, Tendsto C atTop atTop → ∀ ε : ℝ, 0 < ε →
      WithProbabilityOne μ (fun n w ↦
        (1 + ε) / (1 + 2 * ε) * (Real.sqrt (case1LM1 E n w) - ε * C n) ≤
          ‖Matrix.mulVec (matrixSqrt (case1H E μ w))
            ((Real.sqrt n) • (E.γHat n w - E.γ0))‖ ∧
        ‖Matrix.mulVec (matrixSqrt (case1H E μ w))
            ((Real.sqrt n) • (E.γHat n w - E.γ0))‖ ≤
          (1 + 2 * ε) / (1 + ε) * (Real.sqrt (case1LM1 E n w) + ε * C n)) ∧
      WithProbabilityOne μ (fun n w ↦ case1LM1 E n w ≤ (C n) ^ 2 →
        ‖(Real.sqrt n) • (E.γHat n w - E.γ0)‖ ≤
          (1 + 2 * ε) * C n / Real.sqrt (minEigenvalue (case1H E μ w))) ∧
      (StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
          (fun n ↦ C n / Real.sqrt n) →
        WithProbabilityOne μ (fun n w ↦
          case1LM1 E n w ≤ (1 + ε) ^ 2 * (C n) ^ 2))) := by
  intro H
  have h := H 2 1 1 1 1 (Ex cU) μU (assumption1 fair_ulift) hγ_ex Cn tendsto_Cn (1 / 1000)
    (by norm_num)
  exact clause2_fails fair_ulift h.2.1

