-- Prove2me | solution 1 for CPDNetworks.Unknown.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:00:03.549169+00:00
-- url     : https://prove2.me/submissions/f406ad91-8e56-4912-85f3-e4abea8e789f

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Theorems.hex_de.hex_22.Thm_BvH16_opNorm_pow_le_trace_pow
import Theorems.hex_d9.hex_95.Thm_BvH16_symmetrization_opNorm_moment
import Theorems.hex_e3.hex_2c.Thm_BvH16_lemma_2_2
import Theorems.hex_6e.hex_be.Thm_BvH16_proposition_2_1_bounded

open MeasureTheory ProbabilityTheory
open scoped Matrix
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.P11

/-- Independence of a two-copy process on the product space. -/
lemma indep_pair {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    iIndepFun (fun i (z : Ω × Ω) => f (X i z.1, X i z.2)) (P.prod P) := by
  set Φ : Ω × Ω → ι → ℝ × ℝ := fun z i => (X i z.1, X i z.2) with hΦ
  have hΦm : ∀ i, Measurable (fun z : Ω × Ω => (X i z.1, X i z.2)) := fun i =>
    ((hX i).comp measurable_fst).prodMk ((hX i).comp measurable_snd)
  have hV : P.map (fun ω i => X i ω) = Measure.pi (fun i => P.map (X i)) :=
    hind.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)
  have hVm : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ hX
  set e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun i => P.map (X i))
    (fun i => P.map (X i))
  have hlaw : (P.prod P).map (fun z i => (X i z.1, X i z.2)) =
      Measure.pi (fun i => (P.map (X i)).prod (P.map (X i))) := by
    have h1 : (fun z : Ω × Ω => fun i => (X i z.1, X i z.2)) =
        e.symm ∘ Prod.map (fun ω i => X i ω) (fun ω i => X i ω) := by
      funext z; rfl
    rw [h1, ← Measure.map_map e.symm.measurable (hVm.prodMap hVm),
      ← Measure.map_prod_map _ _ hVm hVm, hV, ← he.map_eq,
      Measure.map_map e.symm.measurable e.measurable]
    simp
  have hcomp : ∀ i, (P.prod P).map (fun z : Ω × Ω => (X i z.1, X i z.2)) =
      (P.map (X i)).prod (P.map (X i)) := by
    intro i
    rw [Measure.map_prod_map _ _ (hX i) (hX i)]; rfl
  have hpair : iIndepFun (fun i (z : Ω × Ω) => (X i z.1, X i z.2)) (P.prod P) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hΦm i).aemeasurable), hlaw]
    simp_rw [hcomp]
  exact hpair.comp (fun _ => f) (fun _ => hf)

end CPDNetworks.Unknown.P11


open MeasureTheory ProbabilityTheory
open scoped Matrix
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.P11

lemma opN_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (c • A) = |c| * matrixOpNorm A := by
  unfold matrixOpNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

lemma opN_nonneg' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matrixOpNorm A := by
  unfold matrixOpNorm; exact norm_nonneg _

/-- Crude bound: `‖A‖ ≤ n · max |A_ij|`. -/
lemma opN_le_entries' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, |A i j| ≤ c) : matrixOpNorm A ≤ n * c := by
  unfold matrixOpNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hrow : ∀ i, |(Matrix.toEuclideanLin A x) i| ≤ c * ∑ j, |x j| := by
    intro i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    calc |∑ j, A i j * (WithLp.ofLp x) j| ≤ ∑ j, |A i j * (WithLp.ofLp x) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, c * |x j| := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
      _ = c * ∑ j, |x j| := by rw [Finset.mul_sum]
  have hcs : (∑ j, |x j|) ^ 2 ≤ n * ∑ j, ‖x j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => |x j|)
    simpa [Real.norm_eq_abs, sq_abs] using this
  rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ n * c), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖(Matrix.toEuclideanLin A x) i‖ ^ 2 ≤ ∑ _i : Fin n, (c * ∑ j, |x j|) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
    _ = n * c ^ 2 * (∑ j, |x j|) ^ 2 := by simp; ring
    _ ≤ n * c ^ 2 * (n * ∑ j, ‖x j‖ ^ 2) := by gcongr
    _ = (n * c) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by ring

lemma continuous_opN {n : ℕ} :
    Continuous (fun M : Fin n → Fin n → ℝ => matrixOpNorm (Matrix.of M)) := by
  unfold matrixOpNorm
  have hL : Continuous (fun M : Fin n → Fin n → ℝ =>
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) := by
    let T : (Fin n → Fin n → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      (LinearMap.toContinuousLinearMap.toLinearMap).comp
        ((Matrix.toEuclideanLin.toLinearMap).comp (Matrix.ofLinearEquiv ℝ).toLinearMap)
    exact T.continuous_of_finiteDimensional
  exact continuous_norm.comp hL

lemma continuous_tracePow {n : ℕ} (k : ℕ) :
    Continuous (fun M : Fin n → Fin n → ℝ => ((Matrix.of M) ^ k).trace) := by
  have : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => (M ^ k).trace) :=
    (continuous_id.pow k).matrix_trace
  exact this

lemma measurable_opN_pow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (W : Fin n → Fin n → Ω → ℝ)
    (hW : ∀ i j, Measurable (W i j)) (k : ℕ) :
    Measurable (fun ω => matrixOpNorm (Matrix.of fun i j => W i j ω) ^ k) := by
  have hm : Measurable (fun ω => fun i j => W i j ω) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => hW i j))
  exact ((continuous_opN.pow k).measurable).comp hm

lemma measurable_tracePow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (W : Fin n → Fin n → Ω → ℝ)
    (hW : ∀ i j, Measurable (W i j)) (k : ℕ) :
    Measurable (fun ω => ((Matrix.of fun i j => W i j ω) ^ k).trace) := by
  have hm : Measurable (fun ω => fun i j => W i j ω) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => hW i j))
  exact ((continuous_tracePow k).measurable).comp hm

end CPDNetworks.Unknown.P11


open MeasureTheory ProbabilityTheory
open scoped Matrix
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.P11

section
set_option linter.unusedSectionVars false
variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : Fin m → Fin m → Ω → ℝ) (σs : ℝ)

/-- The symmetrized, normalized matrix on the product space. -/
noncomputable def Zs (z : Ω × Ω) (i j : Fin m) : ℝ := (W i j z.1 - W i j z.2) / (2 * σs)

lemma Zs_meas (hW : ∀ i j, Measurable (W i j)) (i j : Fin m) :
    Measurable (fun z : Ω × Ω => Zs W σs z i j) :=
  (((hW i j).comp measurable_fst).sub ((hW i j).comp measurable_snd)).div_const _

lemma Zs_symm (hsym : ∀ i j w, W i j w = W j i w) (i j : Fin m) (z : Ω × Ω) :
    Zs W σs z i j = Zs W σs z j i := by
  simp only [Zs, hsym i j]

lemma Zs_indep (hW : ∀ i j, Measurable (W i j))
    (hind : iIndepFun (fun p : {p : Fin m × Fin m // p.1 ≤ p.2} => W p.1.1 p.1.2) P) :
    iIndepFun (fun q : {q : Fin m × Fin m // q.1 ≤ q.2} =>
      fun z : Ω × Ω => Zs W σs z q.1.1 q.1.2) (P.prod P) := by
  have := indep_pair P (fun q : {q : Fin m × Fin m // q.1 ≤ q.2} => W q.1.1 q.1.2)
    (fun q => hW _ _) hind (fun x : ℝ × ℝ => (x.1 - x.2) / (2 * σs))
    ((measurable_fst.sub measurable_snd).div_const _)
  exact this

lemma Zs_sd (hW : ∀ i j, Measurable (W i j)) (i j : Fin m) :
    (P.prod P).map (fun z => Zs W σs z i j) = (P.prod P).map (fun z => -Zs W σs z i j) := by
  have hsw : (P.prod P).map Prod.swap = P.prod P := Measure.prod_swap
  conv_lhs => rw [← hsw]
  rw [Measure.map_map (Zs_meas W σs hW i j) measurable_swap]
  congr 1
  funext z
  simp only [Function.comp, Zs, Prod.fst_swap, Prod.snd_swap]
  ring

lemma Zs_bd (hσs : 0 < σs) (hbd : ∀ i j, ∀ᵐ w ∂P, |W i j w| ≤ σs) (i j : Fin m) :
    ∀ᵐ z ∂(P.prod P), |Zs W σs z i j| ≤ 1 := by
  have h1 : ∀ᵐ z ∂(P.prod P), |W i j z.1| ≤ σs :=
    (Measure.quasiMeasurePreserving_fst).ae (hbd i j)
  have h2 : ∀ᵐ z ∂(P.prod P), |W i j z.2| ≤ σs :=
    (Measure.quasiMeasurePreserving_snd).ae (hbd i j)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [Zs, abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * σs), div_le_one (by linarith)]
  calc |W i j z.1 - W i j z.2| ≤ |W i j z.1| + |W i j z.2| := abs_sub _ _
    _ ≤ 2 * σs := by linarith

lemma int_sq_diff (a : Ω → ℝ) (ha : Measurable a) (C : ℝ) (hbd : ∀ᵐ w ∂P, |a w| ≤ C)
    (hcent : ∫ w, a w ∂P = 0) :
    ∫ z, (a z.1 - a z.2) ^ 2 ∂(P.prod P) = 2 * ∫ w, a w ^ 2 ∂P := by
  have hai : Integrable a P := Integrable.of_bound ha.aestronglyMeasurable C
    (by filter_upwards [hbd] with w hw; rwa [Real.norm_eq_abs])
  have ha2 : Integrable (fun w => a w ^ 2) P := Integrable.of_bound
    (ha.pow_const 2).aestronglyMeasurable (C ^ 2) (by
      filter_upwards [hbd] with w hw
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
  have e : ∀ z : Ω × Ω, (a z.1 - a z.2) ^ 2 =
      a z.1 ^ 2 * 1 + 1 * a z.2 ^ 2 - 2 * (a z.1 * a z.2) := by intro z; ring
  simp_rw [e]
  have i1 : Integrable (fun z : Ω × Ω => a z.1 ^ 2 * 1) (P.prod P) :=
    ha2.mul_prod (integrable_const 1)
  have i2 : Integrable (fun z : Ω × Ω => 1 * a z.2 ^ 2) (P.prod P) :=
    (integrable_const 1).mul_prod ha2
  have i3 : Integrable (fun z : Ω × Ω => a z.1 * a z.2) (P.prod P) := hai.mul_prod hai
  have i12 : Integrable (fun z : Ω × Ω => a z.1 ^ 2 * 1 + 1 * a z.2 ^ 2) (P.prod P) := i1.add i2
  rw [integral_sub i12 (i3.const_mul 2), integral_add i1 i2,
    integral_prod_mul (fun w => a w ^ 2) (fun _ => (1:ℝ)),
    integral_prod_mul (fun _ => (1:ℝ)) (fun w => a w ^ 2), integral_const_mul,
    integral_prod_mul a a, hcent]
  simp; ring

end

end CPDNetworks.Unknown.P11


open MeasureTheory ProbabilityTheory
open scoped Matrix
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.P11

set_option linter.unusedSectionVars false

lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma goe_symm (r : ℕ) (g : {q : Fin r × Fin r // q.1 ≤ q.2} → ℝ) :
    (Matrix.of fun i j : Fin r => g ⟨(min i j, max i j), min_le_max⟩).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Matrix.of_apply]
  congr 2; simp [min_comm, max_comm]

lemma goe_trace_bound (r p : ℕ) (hp : 2 ≤ p) :
    ∫ g, ((Matrix.of fun i j : Fin r => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p)).trace
        ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) ≤
      r * (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p) := by
  obtain ⟨hYi, hYb⟩ := BvH16.lemma_2_2 r p hp
  have hT := fun g => BvH16.opNorm_pow_le_trace_pow r p (by omega) _ (goe_symm r g)
  calc _ ≤ ∫ g, (r : ℝ) * matrixOpNorm (Matrix.of fun i j : Fin r =>
          g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p)
          ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun g =>
            le_trans (pow_nonneg (opN_nonneg' _) _) (hT g).1
        · exact hYi.const_mul _
        · exact Filter.Eventually.of_forall fun g => (hT g).2
    _ = r * ∫ g, matrixOpNorm (Matrix.of fun i j : Fin r =>
          g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p)
          ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) :=
        integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hYb (by positivity)

section
variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : Fin m → Fin m → Ω → ℝ) (σs : ℝ)

lemma Zs_sq_int (hW : ∀ i j, Measurable (W i j)) (hσs : 0 < σs)
    (hbd : ∀ i j, ∀ᵐ w ∂P, |W i j w| ≤ σs) (hcent : ∀ i j, ∫ w, W i j w ∂P = 0) (i j : Fin m) :
    ∫ z, Zs W σs z i j ^ 2 ∂(P.prod P) = variance (W i j) P / (2 * σs ^ 2) := by
  have e : ∀ z : Ω × Ω, Zs W σs z i j ^ 2 = (W i j z.1 - W i j z.2) ^ 2 / (4 * σs ^ 2) := by
    intro z; simp only [Zs]; rw [div_pow]; ring
  simp_rw [e]
  rw [integral_div, int_sq_diff P (W i j) (hW i j) σs (hbd i j) (hcent i j),
    variance_of_integral_eq_zero (hW i j).aemeasurable (hcent i j)]
  field_simp; ring

lemma moment_bound (hm : 1 ≤ m) (hW : ∀ i j, Measurable (W i j))
    (hsym : ∀ i j w, W i j w = W j i w)
    (hind : iIndepFun (fun p : {p : Fin m × Fin m // p.1 ≤ p.2} => W p.1.1 p.1.2) P)
    (hcent : ∀ i j, ∫ w, W i j w ∂P = 0) (hσs : 0 < σs)
    (hbd : ∀ i j, ∀ᵐ w ∂P, |W i j w| ≤ σs) (p : ℕ) (hp : 2 ≤ p) :
    ∫ ω, matrixOpNorm (Matrix.of fun i j => W i j ω) ^ (2 * p) ∂P ≤
      m * (2 * Real.sqrt 2 * (⨆ i, Real.sqrt (∑ j, variance (W i j) P)) +
        8 * Real.sqrt 2 * σs * Real.sqrt p) ^ (2 * p) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set σ := ⨆ i, Real.sqrt (∑ j, variance (W i j) P) with hσdef
  set Z : Fin m → Fin m → Ω × Ω → ℝ := fun i j z => Zs W σs z i j with hZ
  set σZ2 := ⨆ i, ∑ j, ∫ z, Z i j z ^ 2 ∂(P.prod P) with hσZ2
  set r := ⌈σZ2⌉₊ + p with hrdef
  have hr : σZ2 + p ≤ (r : ℝ) := by
    rw [hrdef]; push_cast; linarith [Nat.le_ceil σZ2]
  have hσ0 : 0 ≤ σ := le_trans (Real.sqrt_nonneg (∑ j, variance (W ⟨0, hm⟩ j) P))
    (le_ciSup (f := fun i => Real.sqrt (∑ j, variance (W i j) P))
      (Set.finite_range _).bddAbove (⟨0, hm⟩ : Fin m))
  have hσZ2le : σZ2 ≤ σ ^ 2 / (2 * σs ^ 2) := by
    apply ciSup_le; intro i
    simp only [hZ]
    simp_rw [Zs_sq_int P W σs hW hσs hbd hcent i]
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hs : 0 ≤ ∑ j, variance (W i j) P := Finset.sum_nonneg fun j _ => variance_nonneg _ _
    have h1 : Real.sqrt (∑ j, variance (W i j) P) ≤ σ :=
      le_ciSup (f := fun i => Real.sqrt (∑ j, variance (W i j) P)) (Set.finite_range _).bddAbove i
    calc ∑ j, variance (W i j) P = Real.sqrt (∑ j, variance (W i j) P) ^ 2 :=
          (Real.sq_sqrt hs).symm
      _ ≤ σ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hσZ20 : 0 ≤ σZ2 := le_trans
    (Finset.sum_nonneg fun j _ => integral_nonneg fun z => sq_nonneg (Z ⟨0, hm⟩ j z))
    (le_ciSup (f := fun i => ∑ j, ∫ z, Z i j z ^ 2 ∂(P.prod P))
      (Set.finite_range _).bddAbove (⟨0, hm⟩ : Fin m))
  have hrpos : (0 : ℝ) < r := by rw [hrdef]; positivity
  -- step A: symmetrization
  have hA := BvH16.symmetrization_opNorm_moment m (2 * p) (by omega) P W σs hW hbd hcent
  -- step B: rescaling
  have hB : ∀ z : Ω × Ω, matrixOpNorm (Matrix.of fun i j => W i j z.1 - W i j z.2) ^ (2 * p) =
      (2 * σs) ^ (2 * p) * matrixOpNorm (Matrix.of fun i j => Z i j z) ^ (2 * p) := by
    intro z
    have : (Matrix.of fun i j => W i j z.1 - W i j z.2) = (2 * σs) • Matrix.of fun i j => Z i j z := by
      ext i j; simp only [hZ, Zs, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; field_simp
    rw [this, opN_smul, abs_of_pos (by linarith), mul_pow]
  have hZsym : ∀ z, (Matrix.of fun i j => Z i j z).IsSymm := by
    intro z; apply Matrix.IsSymm.ext; intro i j
    simp only [Matrix.of_apply, hZ]; exact Zs_symm W σs hsym j i z
  have hT := fun z => BvH16.opNorm_pow_le_trace_pow m p (by omega) _ (hZsym z)
  have hZm : ∀ i j, Measurable (Z i j) := fun i j => Zs_meas W σs hW i j
  have hZbd : ∀ᵐ z ∂(P.prod P), ∀ i j, |Z i j z| ≤ 1 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact Zs_bd P W σs hσs hbd i j
  have hD : Integrable (fun z => ((Matrix.of fun i j => Z i j z) ^ (2 * p)).trace) (P.prod P) := by
    refine Integrable.of_bound (measurable_tracePow Z hZm _).aestronglyMeasurable
      (m * ((m : ℝ) * 1) ^ (2 * p)) ?_
    filter_upwards [hZbd] with z hz
    have h0 : 0 ≤ ((Matrix.of fun i j => Z i j z) ^ (2 * p)).trace :=
      le_trans (pow_nonneg (opN_nonneg' _) _) (hT z).1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine (hT z).2.trans ?_
    gcongr
    · exact opN_nonneg' _
    · exact opN_le_entries' _ 1 zero_le_one hz
  have hE := BvH16.proposition_2_1_bounded m p r (by omega) (P.prod P) Z hZm
    (fun i j z => Zs_symm W σs hsym i j z) (Zs_indep P W σs hW hind)
    (fun i j => Zs_sd P W σs hW i j) (fun i j => Zs_bd P W σs hσs hbd i j) hr
  have hF := goe_trace_bound r p hp
  have hchain : ∫ ω, matrixOpNorm (Matrix.of fun i j => W i j ω) ^ (2 * p) ∂P ≤
      m * ((2 * σs) * (2 * Real.sqrt r + 2 * Real.sqrt (2 * p))) ^ (2 * p) := by
    calc _ ≤ _ := hA
      _ = (2 * σs) ^ (2 * p) * ∫ z, matrixOpNorm (Matrix.of fun i j => Z i j z) ^ (2 * p)
            ∂(P.prod P) := by simp_rw [hB]; exact integral_const_mul _ _
      _ ≤ (2 * σs) ^ (2 * p) * ∫ z, ((Matrix.of fun i j => Z i j z) ^ (2 * p)).trace
            ∂(P.prod P) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
            pow_nonneg (opN_nonneg' _) _) hD (Filter.Eventually.of_forall fun z => (hT z).1)
      _ ≤ (2 * σs) ^ (2 * p) * ((m / r : ℝ) *
            (r * (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p))) := by
          gcongr
          exact hE.trans (mul_le_mul_of_nonneg_left hF (by positivity))
      _ = _ := by
          generalize (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) = B
          rw [mul_pow]; field_simp; rw [mul_pow, mul_pow]
  refine hchain.trans ?_
  gcongr
  -- the arithmetic
  have hr' : (r : ℝ) ≤ σ ^ 2 / (2 * σs ^ 2) + (p + 1) := by
    have := Nat.ceil_lt_add_one hσZ20
    rw [hrdef]; push_cast; linarith
  have hsq : Real.sqrt r ≤ σ / (Real.sqrt 2 * σs) + Real.sqrt 2 * Real.sqrt p := by
    have h1 : Real.sqrt (σ ^ 2 / (2 * σs ^ 2)) = σ / (Real.sqrt 2 * σs) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hσ0, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσs.le]
    have h2 : Real.sqrt ((p : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt p := by
      rw [← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    calc Real.sqrt r ≤ Real.sqrt (σ ^ 2 / (2 * σs ^ 2) + (p + 1)) := Real.sqrt_le_sqrt hr'
      _ ≤ Real.sqrt (σ ^ 2 / (2 * σs ^ 2)) + Real.sqrt (p + 1) :=
          sqrt_add_le' (by positivity) (by positivity)
      _ ≤ _ := by rw [h1]; linarith
  have h2p : Real.sqrt (2 * (p : ℝ)) = Real.sqrt 2 * Real.sqrt p :=
    Real.sqrt_mul (by norm_num) _
  rw [h2p]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  calc 2 * σs * (2 * Real.sqrt r + 2 * (Real.sqrt 2 * Real.sqrt p))
      ≤ 2 * σs * (2 * (σ / (Real.sqrt 2 * σs) + Real.sqrt 2 * Real.sqrt p) +
          2 * (Real.sqrt 2 * Real.sqrt p)) := by gcongr
    _ = 2 * Real.sqrt 2 * σ + 8 * Real.sqrt 2 * σs * Real.sqrt p := by
        field_simp
        nlinarith [hs2]

end

end CPDNetworks.Unknown.P11


open MeasureTheory ProbabilityTheory
open scoped Matrix
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.P11

set_option linter.unusedSectionVars false

section
variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : Fin m → Fin m → Ω → ℝ) (σs : ℝ)

lemma markov_pow (g : Ω → ℝ) (hg0 : ∀ w, 0 ≤ g w) (k : ℕ)
    (hint : Integrable (fun w => g w ^ k) P) (t : ℝ) (ht : 0 < t) :
    t ^ k * P.real {w | t ≤ g w} ≤ ∫ w, g w ^ k ∂P := by
  have hsub : {w | t ≤ g w} ⊆ {w | t ^ k ≤ g w ^ k} := by
    intro w hw
    exact pow_le_pow_left₀ ht.le hw k
  calc t ^ k * P.real {w | t ≤ g w} ≤ t ^ k * P.real {w | t ^ k ≤ g w ^ k} := by
        exact mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _))
          (pow_nonneg ht.le k)
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun w => pow_nonneg (hg0 w) k) hint _

lemma opN_pow_integrable (hW : ∀ i j, Measurable (W i j)) (hσs : 0 < σs)
    (hbd : ∀ i j, ∀ᵐ w ∂P, |W i j w| ≤ σs) (k : ℕ) :
    Integrable (fun w => matrixOpNorm (Matrix.of fun i j => W i j w) ^ k) P := by
  refine Integrable.of_bound (measurable_opN_pow W hW k).aestronglyMeasurable
    (((m : ℝ) * σs) ^ k) ?_
  have hall : ∀ᵐ w ∂P, ∀ i j, |W i j w| ≤ σs := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hbd i j
  filter_upwards [hall] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (opN_nonneg' _) _)]
  exact pow_le_pow_left₀ (opN_nonneg' _) (opN_le_entries' _ σs hσs.le hw) k

lemma second_moment (hm : 1 ≤ m) (hW : ∀ i j, Measurable (W i j))
    (hsym : ∀ i j w, W i j w = W j i w)
    (hcent : ∀ i j, ∫ w, W i j w ∂P = 0) (hσs : 0 < σs)
    (hbd : ∀ i j, ∀ᵐ w ∂P, |W i j w| ≤ σs) :
    ∫ ω, matrixOpNorm (Matrix.of fun i j => W i j ω) ^ (2 * 1) ∂P ≤
      m * (⨆ i, Real.sqrt (∑ j, variance (W i j) P)) ^ 2 := by
  set σ := ⨆ i, Real.sqrt (∑ j, variance (W i j) P) with hσdef
  have hsq : ∀ i j, Integrable (fun w => W i j w ^ 2) P := fun i j =>
    Integrable.of_bound ((hW i j).pow_const 2).aestronglyMeasurable (σs ^ 2) (by
      filter_upwards [hbd i j] with w hw
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
  have htr : ∀ w, ((Matrix.of fun i j => W i j w) ^ (2 * 1)).trace =
      ∑ i, ∑ j, W i j w ^ 2 := by
    intro w
    rw [show 2 * 1 = 2 from rfl, sq, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have hsymM : ∀ w, (Matrix.of fun i j => W i j w).IsSymm := by
    intro w; apply Matrix.IsSymm.ext; intro i j; simp only [Matrix.of_apply]; exact hsym j i w
  have hint : Integrable (fun w => ∑ i, ∑ j, W i j w ^ 2) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hsq i j
  calc ∫ ω, matrixOpNorm (Matrix.of fun i j => W i j ω) ^ (2 * 1) ∂P
      ≤ ∫ ω, ∑ i, ∑ j, W i j ω ^ 2 ∂P := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
          pow_nonneg (opN_nonneg' _) _) hint
        exact Filter.Eventually.of_forall fun w => by
          dsimp only; rw [← htr w]; exact (BvH16.opNorm_pow_le_trace_pow m 1 le_rfl _ (hsymM w)).1
    _ = ∑ i, ∑ j, variance (W i j) P := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hsq i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hsq i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [variance_of_integral_eq_zero (hW i j).aemeasurable (hcent i j)]
    _ ≤ ∑ _i : Fin m, σ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hs : 0 ≤ ∑ j, variance (W i j) P :=
          Finset.sum_nonneg fun j _ => variance_nonneg _ _
        have h1 : Real.sqrt (∑ j, variance (W i j) P) ≤ σ :=
          le_ciSup (f := fun i => Real.sqrt (∑ j, variance (W i j) P))
            (Set.finite_range _).bddAbove i
        calc ∑ j, variance (W i j) P = Real.sqrt (∑ j, variance (W i j) P) ^ 2 :=
              (Real.sq_sqrt hs).symm
          _ ≤ σ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = m * σ ^ 2 := by simp

end

end CPDNetworks.Unknown.P11

open CPDNetworks.Unknown.P11 in
theorem solution : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ cε : ℝ, 0 < cε ∧
    ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Fin m → Fin m → Ω → ℝ) (σstar : ℝ),
      1 ≤ m →
      (∀ i j, Measurable (W i j)) →
      (∀ i j w, W i j w = W j i w) →
      iIndepFun (fun p : {p : Fin m × Fin m // p.1 ≤ p.2} => W p.1.1 p.1.2) P →
      (∀ i j, ∫ w, W i j w ∂P = 0) →
      0 < σstar →
      (∀ i j, ∀ᵐ w ∂P, |W i j w| ≤ σstar) →
      ∀ x : ℝ, 0 ≤ x →
        (P {w | 2 * Real.sqrt 2 * (1 + ε) * (⨆ i, Real.sqrt (∑ j, variance (W i j) P)) + x ≤
            matrixOpNorm (Matrix.of fun i j => W i j w)}).toReal ≤
          m * Real.exp (-x ^ 2 / (cε * σstar ^ 2)) := by
  intro ε hε hε2
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  refine ⟨512 / Real.log (1 + ε), by positivity, ?_⟩
  intro m Ω _ P _ W σs hm hW hsym hind hcent hσs hbd x hx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set σ := ⨆ i, Real.sqrt (∑ j, variance (W i j) P) with hσdef
  have hσ0 : 0 ≤ σ := le_trans (Real.sqrt_nonneg (∑ j, variance (W ⟨0, hm⟩ j) P))
    (le_ciSup (f := fun i => Real.sqrt (∑ j, variance (W i j) P))
      (Set.finite_range _).bddAbove (⟨0, hm⟩ : Fin m))
  set u := 2 * Real.sqrt 2 * (1 + ε) * σ + x with hu
  set g : Ω → ℝ := fun w => matrixOpNorm (Matrix.of fun i j => W i j w) with hg
  have hg0 : ∀ w, 0 ≤ g w := fun w => opN_nonneg' _
  change P.real {w | u ≤ g w} ≤ _
  set X := x ^ 2 / (512 * σs ^ 2) with hX
  have hexp : x ^ 2 / (512 / Real.log (1 + ε) * σs ^ 2) = X * Real.log (1 + ε) := by
    rw [hX]; field_simp
  rw [neg_div, hexp]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have hP1 : P.real {w | u ≤ g w} ≤ 1 := measureReal_le_one
  rcases lt_or_ge X 2 with hX2 | hX2
  · -- small deviations: Chebyshev
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · subst hx0
      have : X = 0 := by rw [hX]; simp
      rw [this]; simp; linarith
    have hupos : 0 < u := by rw [hu]; positivity
    have hM := markov_pow P g hg0 (2 * 1) (opN_pow_integrable P W σs hW hσs hbd _) u hupos
    have hS := second_moment P W σs hm hW hsym hcent hσs hbd
    have hu2 : 8 * σ ^ 2 ≤ u ^ 2 := by
      have h1 : 2 * Real.sqrt 2 * σ ≤ u := by
        rw [hu]; nlinarith [mul_nonneg hs2pos.le hσ0]
      have h2 : (2 * Real.sqrt 2 * σ) ^ 2 = 8 * σ ^ 2 := by nlinarith [hs2]
      rw [← h2]; exact pow_le_pow_left₀ (by positivity) h1 2
    have hprob : P.real {w | u ≤ g w} ≤ m / 8 := by
      have h3 : u ^ 2 * P.real {w | u ≤ g w} ≤ m * σ ^ 2 := by
        simpa using hM.trans hS
      have h4 : u ^ 2 * P.real {w | u ≤ g w} ≤ u ^ 2 * (m / 8) := by
        nlinarith [measureReal_nonneg (μ := P) (s := {w | u ≤ g w})]
      exact le_of_mul_le_mul_left h4 (by positivity)
    have hE : (1 : ℝ) / 8 ≤ Real.exp (-(X * Real.log (1 + ε))) := by
      have h1 : X * Real.log (1 + ε) ≤ Real.log 8 := by
        have h5 : Real.log (1 + ε) ≤ Real.log (3 / 2) :=
          Real.log_le_log (by linarith) (by linarith)
        have h6 : 2 * Real.log (3 / 2) ≤ Real.log 8 := by
          rw [← Real.log_rpow (by norm_num)]
          exact Real.log_le_log (by positivity) (by norm_num)
        nlinarith [hX2.le, sq_nonneg x, (by positivity : 0 ≤ X)]
      calc (1 : ℝ) / 8 = Real.exp (-Real.log 8) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    calc P.real {w | u ≤ g w} ≤ m / 8 := hprob
      _ = m * (1 / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
  · -- large deviations: moment method with p = ⌊X⌋
    set p := ⌊X⌋₊ with hpdef
    have hp2 : 2 ≤ p := by
      rw [hpdef]; exact Nat.le_floor (by exact_mod_cast hX2)
    have hpX : (p : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hXp : X < p + 1 := Nat.lt_floor_add_one X
    have hxpos : 0 < x := by
      by_contra h
      have : x = 0 := le_antisymm (not_lt.mp h) hx
      rw [hX, this] at hX2; norm_num at hX2
    have hupos : 0 < u := by rw [hu]; positivity
    have hM := markov_pow P g hg0 (2 * p) (opN_pow_integrable P W σs hW hσs hbd _) u hupos
    have hB := moment_bound P W σs hm hW hsym hind hcent hσs hbd p hp2
    have hK : 8 * Real.sqrt 2 * σs * Real.sqrt p ≤ x / 2 := by
      have h1 : (8 * Real.sqrt 2 * σs * Real.sqrt p) ^ 2 ≤ (x / 2) ^ 2 := by
        have e : (8 * Real.sqrt 2 * σs * Real.sqrt p) ^ 2 = 128 * σs ^ 2 * p := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]; ring
        rw [e]
        have : (p : ℝ) * (512 * σs ^ 2) ≤ x ^ 2 := by
          rw [hX] at hpX; rwa [le_div_iff₀ (by positivity)] at hpX
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
    have hbase : 2 * Real.sqrt 2 * σ + 8 * Real.sqrt 2 * σs * Real.sqrt p ≤ u / (1 + ε) := by
      rw [le_div_iff₀ (by linarith), hu]
      nlinarith [mul_nonneg hs2pos.le hσ0]
    have hbase0 : 0 ≤ 2 * Real.sqrt 2 * σ + 8 * Real.sqrt 2 * σs * Real.sqrt p := by positivity
    have hprob : P.real {w | u ≤ g w} ≤ m * ((1 + ε)⁻¹) ^ (2 * p) := by
      have h1 : u ^ (2 * p) * P.real {w | u ≤ g w} ≤ m * (u / (1 + ε)) ^ (2 * p) :=
        hM.trans (hB.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hbase0 hbase _) (by positivity)))
      rw [div_eq_mul_inv, mul_pow, ← mul_assoc, mul_comm (m : ℝ), mul_assoc] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hE : ((1 + ε)⁻¹) ^ (2 * p) ≤ Real.exp (-(X * Real.log (1 + ε))) := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < ((1 + ε)⁻¹) ^ (2 * p)), Real.log_pow,
        Real.log_inv]
      apply Real.exp_le_exp.mpr
      have : X ≤ 2 * p := by push_cast; linarith
      push_cast
      nlinarith
    calc P.real {w | u ≤ g w} ≤ m * ((1 + ε)⁻¹) ^ (2 * p) := hprob
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
