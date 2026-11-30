-- Prove2me | solution 1 for IncoherentPurity.Adaptive.gaussian_product_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:44.12588+00:00
-- url     : https://prove2.me/submissions/f22f18cb-ac29-4f0d-8277-9de955a89ae3

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-! ## One-dimensional Gaussian tools -/

lemma aux_gpr_exp_int (v : NNReal) (c : ℝ) : Integrable (fun x : ℝ => Real.exp (c * x)) (gaussianReal 0 v) := by
  have h := (mgf_pos_iff (X := id) (μ := gaussianReal 0 v) (t := c)).1 (by
    rw [mgf_id_gaussianReal]; exact Real.exp_pos _)
  simpa using h

lemma aux_gpr_exp_abs_int (v : NNReal) (C : ℝ) :
    Integrable (fun x : ℝ => Real.exp (C * |x|)) (gaussianReal 0 v) := by
  refine ((aux_gpr_exp_int v C).add (aux_gpr_exp_int v (-C))).mono' (by fun_prop) (ae_of_all _ (fun x => ?_))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Pi.add_apply]
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; have := (Real.exp_pos (-C * x)).le; linarith
  · rw [h]; have := (Real.exp_pos (C * x)).le; simp only [mul_neg, neg_mul] at *; linarith

lemma aux_gpr_pdf_deriv (v : ℝ) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 (Real.toNNReal v)) (-(x / v) * gaussianPDFReal 0 (Real.toNNReal v) x) x := by
  have hv' : ((Real.toNNReal v : NNReal) : ℝ) = v := Real.coe_toNNReal _ hv.le
  have : gaussianPDFReal 0 (Real.toNNReal v) = fun x => (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(x - 0)^2 / (2 * v)) := by
    funext x; rw [gaussianPDFReal, hv']
  rw [this]
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0)^2 / (2 * v)) (-(x / v)) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const (2 * v)
    have e : (-((2:ℕ) * x ^ (2-1) : ℝ)) / (2 * v) = -(x / v) := by
      norm_num; field_simp
    rw [e] at this
    simpa using this
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
  refine h2.congr_deriv ?_
  beta_reduce
  ring

/-- One-dimensional Gaussian integration by parts (Stein's identity). -/
lemma aux_gpr_stein1 (v : ℝ) (hv : 0 < v) (g g' : ℝ → ℝ) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (A C : ℝ)
    (hb : ∀ x, |g x| ≤ A * Real.exp (C * |x|)) (hb1 : ∀ x, |x * g x| ≤ A * Real.exp (C * |x|))
    (hb' : ∀ x, |g' x| ≤ A * Real.exp (C * |x|)) :
    ∫ x, x * g x ∂gaussianReal 0 (Real.toNNReal v) = v * ∫ x, g' x ∂gaussianReal 0 (Real.toNNReal v) := by
  set N := gaussianReal 0 (Real.toNNReal v)
  have hv0 : Real.toNNReal v ≠ 0 := by simpa using hv
  have hgc : Continuous g := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  have hdom := (aux_gpr_exp_abs_int (Real.toNNReal v) C).const_mul A
  have i0 : Integrable g N := hdom.mono' hgc.aestronglyMeasurable (ae_of_all _ (fun x => hb x))
  have i1 : Integrable (fun x => x * g x) N :=
    hdom.mono' (by fun_prop) (ae_of_all _ (fun x => hb1 x))
  have i2 : Integrable g' N := hdom.mono' hg'.aestronglyMeasurable (ae_of_all _ (fun x => hb' x))
  -- transfer to Lebesgue
  have tr : ∀ f : ℝ → ℝ, Integrable f N →
      Integrable (fun x => gaussianPDFReal 0 (Real.toNNReal v) x * f x) := by
    intro f hf
    rw [show N = volume.withDensity (gaussianPDF 0 (Real.toNNReal v)) from
      gaussianReal_of_var_ne_zero _ hv0, integrable_withDensity_iff_integrable_smul'
        (measurable_gaussianPDF _ _) (ae_of_all _ (fun _ => by simp [gaussianPDF]))] at hf
    refine hf.congr (ae_of_all _ (fun x => ?_))
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  rw [integral_gaussianReal_eq_integral_smul hv0, integral_gaussianReal_eq_integral_smul hv0]
  simp only [smul_eq_mul]
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := gaussianPDFReal 0 (Real.toNNReal v))
    (u' := g') (v' := fun x => -(x / v) * gaussianPDFReal 0 (Real.toNNReal v) x)
    (fun x _ => hd x) (fun x _ => aux_gpr_pdf_deriv v hv x)
    (by
      have := (tr _ i1).const_mul (-(1 / v))
      refine this.congr (ae_of_all _ (fun x => ?_))
      simp only [Pi.mul_apply]; field_simp)
    (by
      refine (tr _ i2).congr (ae_of_all _ (fun x => ?_))
      simp only [Pi.mul_apply]; ring)
    (by
      refine (tr _ i0).congr (ae_of_all _ (fun x => ?_))
      simp only [Pi.mul_apply]; ring)
  have e1 : ∫ x, g x * (-(x / v) * gaussianPDFReal 0 (Real.toNNReal v) x) =
      -(1 / v) * ∫ x, gaussianPDFReal 0 (Real.toNNReal v) x * (x * g x) := by
    rw [← integral_const_mul]; congr 1; funext x; field_simp
  have e2 : ∫ x, g' x * gaussianPDFReal 0 (Real.toNNReal v) x =
      ∫ x, gaussianPDFReal 0 (Real.toNNReal v) x * g' x := by
    congr 1; funext x; ring
  rw [e1, e2] at ibp
  field_simp at ibp ⊢
  linarith

/-! ## Multivariate Stein identity for the product Gaussian prior -/

/-- Dominating function. -/
def aux_gprB {m : ℕ} (C : ℝ) (θ : Vec m) : ℝ := ∏ k, Real.exp (C * |θ k|)

lemma aux_gprB_int {m : ℕ} (v : ℝ) (C : ℝ) : Integrable (aux_gprB (m := m) C) (gaussianPrior m v) := by
  unfold aux_gprB gaussianPrior
  exact Integrable.fintype_prod (fun _ => aux_gpr_exp_abs_int _ C)

lemma aux_gprB_pos {m : ℕ} (C : ℝ) (θ : Vec m) : 0 < aux_gprB C θ :=
  Finset.prod_pos (fun _ _ => Real.exp_pos _)

lemma aux_gprB_insertNth {m : ℕ} (C : ℝ) (k : Fin (m+1)) (x : ℝ) (y : Fin m → ℝ) :
    aux_gprB C (Fin.insertNth k x y) = (∏ j, Real.exp (C * |y j|)) * Real.exp (C * |x|) := by
  unfold aux_gprB
  rw [Fin.prod_univ_succAbove _ k]
  simp [mul_comm]

lemma aux_gpr_insertNth_update {m : ℕ} (k : Fin (m+1)) (x y' : ℝ) (y : Fin m → ℝ) :
    (Fin.insertNth k y' y : Vec (m+1)) = Function.update (Fin.insertNth k x y) k y' := by
  funext l
  rcases Fin.eq_self_or_eq_succAbove k l with rfl | ⟨l', rfl⟩
  · simp
  · rw [Function.update_of_ne (Fin.succAbove_ne k l')]; simp

lemma aux_gpr_stein (v : ℝ) (hv : 0 < v) {m : ℕ} (k : Fin m) (g g' : Vec m → ℝ)
    (hgc : Continuous g) (hg'c : Continuous g') (A C : ℝ)
    (hb : ∀ θ, |g θ| ≤ A * aux_gprB C θ) (hb1 : ∀ θ, |θ k * g θ| ≤ A * aux_gprB C θ)
    (hb' : ∀ θ, |g' θ| ≤ A * aux_gprB C θ)
    (hd : ∀ (θ : Vec m) (x : ℝ), HasDerivAt (fun y => g (Function.update θ k y)) (g' (Function.update θ k x)) x) :
    ∫ θ, θ k * g θ ∂gaussianPrior m v = v * ∫ θ, g' θ ∂gaussianPrior m v := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := k.pos; omega⟩
  set N := gaussianReal 0 (Real.toNNReal v)
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m'+1) => N) k).symm
  have hdom := (aux_gprB_int (m := m'+1) v C).const_mul A
  have key : ∀ F : Vec (m'+1) → ℝ, Continuous F → (∀ θ, |F θ| ≤ A * aux_gprB C θ) →
      ∫ θ, F θ ∂gaussianPrior (m'+1) v =
        ∫ y, ∫ x, F (Fin.insertNth k x y) ∂N ∂(Measure.pi fun _ : Fin m' => N) := by
    intro F hF hFb
    have hint : Integrable F (gaussianPrior (m'+1) v) :=
      hdom.mono' hF.aestronglyMeasurable (ae_of_all _ (fun θ => by simpa using hFb θ))
    unfold gaussianPrior at hint ⊢
    rw [← mp.integral_comp' F]
    have hint2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
    rw [integral_prod_symm (fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm p)) hint2]
    rfl
  rw [key _ (by fun_prop) hb1, key _ hg'c hb', ← integral_const_mul]
  congr 1; funext y
  set A' := A * ∏ j, Real.exp (C * |y j|)
  have := aux_gpr_stein1 v hv (fun x => g (Fin.insertNth k x y)) (fun x => g' (Fin.insertNth k x y))
    (fun x => by
      have h := hd (Fin.insertNth k x y) x
      have e : Function.update (Fin.insertNth k x y : Vec (m'+1)) k x = Fin.insertNth k x y :=
        (aux_gpr_insertNth_update k x x y).symm
      rw [e] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y' => ?_))
      simp only
      rw [aux_gpr_insertNth_update k x y' y])
    (hg'c.comp (by fun_prop)) A' C
    (fun x => by have := hb (Fin.insertNth k x y); rw [aux_gprB_insertNth] at this; linarith)
    (fun x => by
      have := hb1 (Fin.insertNth k x y); rw [aux_gprB_insertNth] at this
      simp only [Fin.insertNth_apply_same] at this; linarith)
    (fun x => by have := hb' (Fin.insertNth k x y); rw [aux_gprB_insertNth] at this; linarith)
  simpa only [Fin.insertNth_apply_same] using this

/-! ## The product polynomial -/

lemma aux_gpr_dot_le {m : ℕ} (a θ : Vec m) : |dot a θ| ≤ ∑ k, |a k| * |θ k| := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]

/-- `c_S = ∑_{i∈S} ∑_l |z_i l|`. -/
def aux_gprc {m : ℕ} (z : ℕ → Vec m) (S : Finset ℕ) : ℝ := ∑ i ∈ S, ∑ l, |z i l|

lemma aux_gprc_nonneg {m : ℕ} (z : ℕ → Vec m) (S : Finset ℕ) : 0 ≤ aux_gprc z S :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma aux_gprc_mono {m : ℕ} (z : ℕ → Vec m) {S S' : Finset ℕ} (h : S ⊆ S') : aux_gprc z S ≤ aux_gprc z S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma aux_gprB_mono {m : ℕ} {C C' : ℝ} (h : C ≤ C') (θ : Vec m) : aux_gprB C θ ≤ aux_gprB C' θ :=
  Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (abs_nonneg _)))

lemma aux_gprB_mul {m : ℕ} (C C' : ℝ) (θ : Vec m) : aux_gprB C θ * aux_gprB C' θ = aux_gprB (C + C') θ := by
  unfold aux_gprB; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun _ _ => ?_)
  rw [← Real.exp_add]; ring_nf

lemma aux_gpr_f_bound {m : ℕ} (z : ℕ → Vec m) (S : Finset ℕ) (θ : Vec m) :
    |∏ i ∈ S, (1 + dot (z i) θ)| ≤ aux_gprB (aux_gprc z S) θ := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ S, |1 + dot (z i) θ| ≤ ∏ i ∈ S, Real.exp (∑ k, |z i k| * |θ k|) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
        refine (abs_add_le _ _).trans ?_
        rw [abs_one]
        refine le_trans ?_ (Real.add_one_le_exp _)
        linarith [aux_gpr_dot_le (z i) θ]
    _ = Real.exp (∑ i ∈ S, ∑ k, |z i k| * |θ k|) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ k, aux_gprc z S * |θ k|) := by
        apply Real.exp_le_exp.2
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun k _ => ?_)
        unfold aux_gprc
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        exact Finset.single_le_sum (f := fun l => |z i l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    _ = aux_gprB (aux_gprc z S) θ := by unfold aux_gprB; rw [Real.exp_sum]

lemma aux_gpr_coord_le {m : ℕ} (k : Fin m) (θ : Vec m) : |θ k| ≤ aux_gprB 1 θ := by
  unfold aux_gprB
  rw [← Real.exp_sum]
  have h1 : |θ k| ≤ ∑ l, 1 * |θ l| := by
    simpa using Finset.single_le_sum (f := fun l => |θ l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  linarith [Real.add_one_le_exp (|θ k|), Real.exp_le_exp.2 h1]

lemma aux_gpr_f_cont {m : ℕ} (z : ℕ → Vec m) (S : Finset ℕ) :
    Continuous (fun θ : Vec m => ∏ i ∈ S, (1 + dot (z i) θ)) := by
  unfold dot; fun_prop

lemma aux_gpr_f_int {m : ℕ} (v : ℝ) (z : ℕ → Vec m) (S : Finset ℕ) :
    Integrable (fun θ : Vec m => ∏ i ∈ S, (1 + dot (z i) θ)) (gaussianPrior m v) :=
  (aux_gprB_int v _).mono' (aux_gpr_f_cont z S).aestronglyMeasurable
    (ae_of_all _ (fun θ => by rw [Real.norm_eq_abs]; exact aux_gpr_f_bound z S θ))

lemma aux_gpr_dot_update {m : ℕ} (a θ : Vec m) (k : Fin m) (y : ℝ) :
    dot a (Function.update θ k y) = dot a (Function.update θ k 0) + a k * y := by
  unfold dot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have : ∀ l ∈ Finset.univ.erase k, a l * Function.update θ k y l = a l * Function.update θ k 0 l := by
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.sum_congr rfl this]
  simp; ring

lemma aux_gpr_coord (v : ℝ) (hv : 0 < v) {m : ℕ} (z : ℕ → Vec m) (S : Finset ℕ) (k : Fin m) :
    ∫ θ, θ k * ∏ i ∈ S, (1 + dot (z i) θ) ∂gaussianPrior m v =
      v * ∑ i ∈ S, z i k * ∫ θ, ∏ l ∈ S.erase i, (1 + dot (z l) θ) ∂gaussianPrior m v := by
  set A := 1 + ∑ i ∈ S, |z i k|
  have hA : 1 ≤ A := by simp only [A]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ S) => abs_nonneg (z i k))]
  set C := aux_gprc z S + 1
  have hc0 := aux_gprc_nonneg z S
  have hBle : ∀ θ : Vec m, aux_gprB (aux_gprc z S) θ ≤ A * aux_gprB C θ := fun θ => by
    have := aux_gprB_mono (le_of_lt (lt_add_one (aux_gprc z S))) θ
    have := aux_gprB_pos C θ
    nlinarith
  rw [aux_gpr_stein v hv k (fun θ => ∏ i ∈ S, (1 + dot (z i) θ))
    (fun θ => ∑ i ∈ S, (∏ l ∈ S.erase i, (1 + dot (z l) θ)) * z i k)
    (aux_gpr_f_cont z S) (by unfold dot; fun_prop) A C
    (fun θ => (aux_gpr_f_bound z S θ).trans (hBle θ))
    (fun θ => by
      rw [abs_mul]
      calc |θ k| * |∏ i ∈ S, (1 + dot (z i) θ)| ≤ aux_gprB 1 θ * aux_gprB (aux_gprc z S) θ :=
            mul_le_mul (aux_gpr_coord_le k θ) (aux_gpr_f_bound z S θ) (abs_nonneg _)
              (aux_gprB_pos _ θ).le
        _ = aux_gprB C θ := by rw [aux_gprB_mul, add_comm]
        _ ≤ A * aux_gprB C θ := le_mul_of_one_le_left (aux_gprB_pos _ θ).le hA)
    (fun θ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ S, |(∏ l ∈ S.erase i, (1 + dot (z l) θ)) * z i k|
          ≤ ∑ i ∈ S, |z i k| * aux_gprB (aux_gprc z S) θ := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [abs_mul, mul_comm]
            refine mul_le_mul_of_nonneg_left ((aux_gpr_f_bound z _ θ).trans
              (aux_gprB_mono (aux_gprc_mono z (Finset.erase_subset i S)) θ)) (abs_nonneg _)
        _ = (∑ i ∈ S, |z i k|) * aux_gprB (aux_gprc z S) θ := by rw [Finset.sum_mul]
        _ ≤ A * aux_gprB C θ := by
            have := aux_gprB_mono (le_of_lt (lt_add_one (aux_gprc z S))) θ
            have := aux_gprB_pos (aux_gprc z S) θ
            have : ∑ i ∈ S, |z i k| ≤ A := by simp only [A]; linarith
            nlinarith [Finset.sum_nonneg (fun i (_ : i ∈ S) => abs_nonneg (z i k))])
    (fun θ x => by
      have := HasDerivAt.fun_finsetProd (u := S) (x := x)
        (f := fun i y => 1 + dot (z i) (Function.update θ k y)) (f' := fun i => z i k)
        (fun i _ => by
          have h : (fun y => 1 + dot (z i) (Function.update θ k y)) =
              fun y => (1 + dot (z i) (Function.update θ k 0)) + z i k * y := by
            funext y; rw [aux_gpr_dot_update]; ring
          rw [h]
          simpa using ((hasDerivAt_id x).const_mul (z i k)).const_add (1 + dot (z i) (Function.update θ k 0)))
      simpa [smul_eq_mul] using this)]
  congr 1
  rw [integral_finsetSum _ (fun i _ => (aux_gpr_f_int v z _).mul_const _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_mul_const, mul_comm]

lemma aux_gpr_coord_int {m : ℕ} (v : ℝ) (z : ℕ → Vec m) (S : Finset ℕ) (k : Fin m) :
    Integrable (fun θ : Vec m => θ k * ∏ i ∈ S, (1 + dot (z i) θ)) (gaussianPrior m v) :=
  (aux_gprB_int v (1 + aux_gprc z S)).mono' (by have := aux_gpr_f_cont z S; fun_prop)
    (ae_of_all _ (fun θ => by
      rw [Real.norm_eq_abs, abs_mul, ← aux_gprB_mul]
      exact mul_le_mul (aux_gpr_coord_le k θ) (aux_gpr_f_bound z S θ) (abs_nonneg _)
        (aux_gprB_pos _ θ).le))

lemma aux_gpr_prior_zero (m : ℕ) : gaussianPrior m 0 = Measure.dirac 0 := by
  unfold gaussianPrior
  simp only [Real.toNNReal_zero, gaussianReal_zero_var]
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · have h0 : (0 : Vec m) ∈ Set.pi Set.univ s := fun i _ => h i
    simp [Set.indicator_of_mem h0, Set.indicator_of_mem (h _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h0 : (0 : Vec m) ∉ Set.pi Set.univ s := fun hm => hi (hm i (Set.mem_univ i))
    rw [Set.indicator_of_notMem h0]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])

theorem solution (m : ℕ) (v : ℝ) (hv : 0 ≤ v) (z : ℕ → Vec m)
    (S : Finset ℕ) (j : ℕ) (hj : j ∉ S) :
  ∫ θ, ∏ i ∈ insert j S, (1 + dot (z i) θ) ∂gaussianPrior m v =
    ∫ θ, ∏ i ∈ S, (1 + dot (z i) θ) ∂gaussianPrior m v +
    v * ∑ i ∈ S, dot (z i) (z j) * ∫ θ, ∏ k ∈ S.erase i, (1 + dot (z k) θ) ∂gaussianPrior m v := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [aux_gpr_prior_zero, dot]
  simp_rw [Finset.prod_insert hj]
  have e : (fun θ : Vec m => (1 + dot (z j) θ) * ∏ i ∈ S, (1 + dot (z i) θ)) =
      fun θ => ∏ i ∈ S, (1 + dot (z i) θ) + ∑ k, z j k * (θ k * ∏ i ∈ S, (1 + dot (z i) θ)) := by
    funext θ
    simp only [dot, add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e, integral_add (aux_gpr_f_int v z S)
    (integrable_finsetSum _ (fun k _ => (aux_gpr_coord_int v z S k).const_mul _)),
    integral_finsetSum _ (fun k _ => (aux_gpr_coord_int v z S k).const_mul _)]
  congr 1
  simp_rw [integral_const_mul, aux_gpr_coord v hv z S]
  simp only [dot, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
