-- Prove2me | solution 1 for BQPNotInIP.OracleSep.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:20:11.529842+00:00
-- url     : https://prove2.me/submissions/d2a664a9-bd52-4993-9a95-bf3dfa837ece

import Definitions.hex_1f.hex_fd.Def_BQPNotInIP_OracleSep_Analysis
import Theorems.hex_10.hex_12.Thm_HighDimProb_RandomProcesses_gaussian_pi_integration_by_parts
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder
set_option autoImplicit false
namespace BQPNotInIP.OracleSep.SP
noncomputable abbrev stdG (m : ℕ) : Measure (RVec m) :=
  Measure.pi (fun _ : Fin m => gaussianReal 0 1)
lemma gaussian_eq_map {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) :
    gaussian m S = (stdG m).map (fun g => CFC.sqrt S *ᵥ g) := by
  unfold gaussian multivariateGaussian
  rw [← map_pi_eq_stdGaussian, Measure.map_map, Measure.map_map]
  · congr 1
    funext g
    ext i
    simp
  all_goals fun_prop
instance {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) : IsProbabilityMeasure (gaussian m S) := by
  rw [gaussian_eq_map]
  exact Measure.isProbabilityMeasure_map (by fun_prop)
lemma integrable_coord {m : ℕ} (k : Fin m) : Integrable (fun g : RVec m => g k) (stdG m) := by
  have h := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) k)
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact h.integrable_comp_of_integrable hi
lemma integrable_coord_sq {m : ℕ} (k : Fin m) :
    Integrable (fun g : RVec m => g k ^ 2) (stdG m) := by
  have h := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) k)
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact h.integrable_comp_of_integrable hi
lemma integrable_coord_mul {m : ℕ} (k l : Fin m) :
    Integrable (fun g : RVec m => |g k| * |g l|) (stdG m) := by
  refine Integrable.mono' (((integrable_coord_sq k).add (integrable_coord_sq l)).div_const 2)
    (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := sq_nonneg (|g k| - |g l|)
  have h1 : |g k| ^ 2 = g k ^ 2 := sq_abs _
  have h2 : |g l| ^ 2 = g l ^ 2 := sq_abs _
  simp only [Pi.add_apply]
  nlinarith
lemma clm_apply_sum {m : ℕ} (L : RVec m →L[ℝ] ℝ) (v : RVec m) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [show v = ∑ j, v j • (Pi.single j (1:ℝ) : RVec m) from by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]
lemma opNorm_le_sum {m : ℕ} (L : RVec m →L[ℝ] ℝ) : ‖L‖ ≤ ∑ j, |L (Pi.single j 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  rw [clm_apply_sum L v, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
lemma norm_le_sum_abs {m : ℕ} (y : RVec m) : ‖y‖ ≤ ∑ j, |y j| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
lemma linear_growth {m : ℕ} (f : RVec m → ℝ) (hf : Differentiable ℝ f) (C : ℝ)
    (hb : ∀ j x, |coordDeriv f j x| ≤ C) (y : RVec m) :
    |f y| ≤ |f 0| + (m * C) * ∑ j, |y j| := by
  have hC : ∀ x, ‖fderiv ℝ f x‖ ≤ m * C := fun x =>
    (opNorm_le_sum _).trans (by
      have := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hb j x
      simpa [coordDeriv] using this)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => hC x)
    (Set.mem_univ 0) (Set.mem_univ y)
  rw [sub_zero, Real.norm_eq_abs] at h
  have h0 : 0 ≤ (m : ℝ) * C := (norm_nonneg _).trans (hC 0)
  have := mul_le_mul_of_nonneg_left (norm_le_sum_abs y) h0
  have h2 := abs_sub_abs_le_abs_sub (f y) (f 0)
  linarith
lemma sqrt_mul_entry {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef) (i j : Fin m) :
    ∑ k, CFC.sqrt S i k * CFC.sqrt S j k = S i j := by
  have hsa : IsSelfAdjoint (CFC.sqrt S) := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsym : ∀ a b, CFC.sqrt S a b = CFC.sqrt S b a := by
    intro a b
    have := congrFun (congrFun hsa b) a
    simpa [Matrix.star_apply] using this
  have hmul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have h := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [hsym j k]
lemma hasDerivAt_mulVec_update {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (g : RVec m) (k : Fin m)
    (t : ℝ) : HasDerivAt (fun y => A *ᵥ Function.update g k y) (fun j => A j k) t := by
  rw [hasDerivAt_pi]
  intro j
  have : (fun y => (A *ᵥ Function.update g k y) j) =
      fun y => A j k * y + ∑ l ∈ Finset.univ.erase k, A j l * g l := by
    funext y
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [this]
  have h := ((hasDerivAt_id t).const_mul (A j k)).add_const
    (∑ l ∈ Finset.univ.erase k, A j l * g l)
  simpa using h
lemma mulVec_abs_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (g : RVec m) (j : Fin m) :
    |(A *ᵥ g) j| ≤ ∑ l, |A j l| * |g l| := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]
theorem stein {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef)
    (f : RVec m → ℝ) (hf : ContDiff ℝ 1 f) (C : ℝ) (hb : ∀ j x, |coordDeriv f j x| ≤ C)
    (i : Fin m) :
    ∫ x, x i * f x ∂(gaussian m S) = ∑ j, S i j * ∫ x, coordDeriv f j x ∂(gaussian m S) := by
  obtain _ | n := m
  · exact i.elim0
  rw [gaussian_eq_map]
  set A := CFC.sqrt S with hA
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcd : ∀ j, Continuous (coordDeriv f j) := fun j =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hAm : Measurable (fun g : RVec (n+1) => A *ᵥ g) :=
    (Continuous.measurable (by fun_prop))
  rw [integral_map (f := fun x : RVec (n+1) => x i * f x) hAm.aemeasurable
    ((continuous_apply i).mul hfd.continuous).aestronglyMeasurable]
  simp_rw [integral_map (μ := stdG (n+1)) hAm.aemeasurable (hcd _).aestronglyMeasurable]
  have hgrow := linear_growth f hfd C hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb ⟨0, Nat.succ_pos n⟩ 0)
  have hint_f : ∀ k : Fin (n+1), Integrable (fun g : RVec (n+1) => g k * f (A *ᵥ g)) (stdG (n+1)) := by
    intro k
    refine Integrable.mono' (g := fun g => |g k| * |f 0| + ((n+1 : ℕ) * C) *
        ∑ j, ∑ l, |A j l| * (|g k| * |g l|)) ?_ ?_ ?_
    · refine ((integrable_coord k).abs.mul_const _).add (Integrable.const_mul ?_ _)
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
        (integrable_coord_mul k l).const_mul _
    · exact ((continuous_apply k).mul (hfd.continuous.comp (by fun_prop))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun g => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hgrow (A *ᵥ g)
      have h2 : ∑ j, |(A *ᵥ g) j| ≤ ∑ j, ∑ l, |A j l| * |g l| :=
        Finset.sum_le_sum fun j _ => mulVec_abs_le A g j
      have h3 : |g k| * ∑ j, ∑ l, |A j l| * |g l| = ∑ j, ∑ l, |A j l| * (|g k| * |g l|) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have hgk := abs_nonneg (g k)
      have hmc : 0 ≤ ((n+1 : ℕ) : ℝ) * C := by positivity
      calc |g k| * |f (A *ᵥ g)| ≤ |g k| * (|f 0| + ((n+1:ℕ) * C) * ∑ j, ∑ l, |A j l| * |g l|) :=
            mul_le_mul_of_nonneg_left (h1.trans (by
              have := mul_le_mul_of_nonneg_left h2 hmc; push_cast at this ⊢; linarith)) hgk
        _ = _ := by rw [mul_add, ← h3]; ring
  have hint_fA : Integrable (fun g : RVec (n+1) => f (A *ᵥ g)) (stdG (n+1)) := by
    refine Integrable.mono' (g := fun g => |f 0| + ((n+1 : ℕ) * C) *
        ∑ j, ∑ l, |A j l| * |g l|) ?_ ?_ ?_
    · refine (integrable_const _).add (Integrable.const_mul ?_ _)
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
        (integrable_coord l).abs.const_mul _
    · exact (hfd.continuous.comp (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun g => ?_
      rw [Real.norm_eq_abs]
      have h1 := hgrow (A *ᵥ g)
      have h2 : ∑ j, |(A *ᵥ g) j| ≤ ∑ j, ∑ l, |A j l| * |g l| :=
        Finset.sum_le_sum fun j _ => mulVec_abs_le A g j
      have hmc : 0 ≤ ((n+1 : ℕ) : ℝ) * C := by positivity
      have := mul_le_mul_of_nonneg_left h2 hmc
      push_cast at this h1 ⊢; linarith
  have hint_d : ∀ j, Integrable (fun g : RVec (n+1) => coordDeriv f j (A *ᵥ g)) (stdG (n+1)) :=
    fun j => Integrable.mono' (integrable_const C)
      ((hcd j).comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hb j _)
  have hibp : ∀ k : Fin (n+1), ∫ g, g k * f (A *ᵥ g) ∂(stdG (n+1)) =
      ∑ j, A j k * ∫ g, coordDeriv f j (A *ᵥ g) ∂(stdG (n+1)) := by
    intro k
    have hcol : ∀ g, fderiv ℝ f (A *ᵥ g) (fun j => A j k) =
        ∑ j, A j k * coordDeriv f j (A *ᵥ g) := fun g => by
      rw [clm_apply_sum]; rfl
    have h := HighDimProb.RandomProcesses.gaussian_pi_integration_by_parts k
      (f := fun g => f (A *ᵥ g)) (df := fun g => fderiv ℝ f (A *ᵥ g) (fun j => A j k))
      (fun g t => (hfd _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mulVec_update A g k t))
      hint_fA (by
        simp_rw [hcol]
        exact integrable_finsetSum _ fun j _ => (hint_d j).const_mul _)
      (hint_f k)
    rw [← h]
    simp_rw [hcol]
    rw [integral_finsetSum _ fun j _ => (hint_d j).const_mul _]
    simp_rw [integral_const_mul]
  have hexp : ∀ g : RVec (n+1), (A *ᵥ g) i * f (A *ᵥ g) = ∑ k, A i k * (g k * f (A *ᵥ g)) := by
    intro g
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => (hint_f k).const_mul _]
  simp_rw [integral_const_mul, hibp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sqrt_mul_entry S hS i j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring
lemma integrable_gcoord {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Integrable (fun x : RVec m => x i) (gaussian m S) := by
  rw [gaussian_eq_map, integrable_map_measure (continuous_apply i).aestronglyMeasurable
    (by fun_prop : Measurable fun g : RVec m => CFC.sqrt S *ᵥ g).aemeasurable]
  have : ((fun x : RVec m => x i) ∘ fun g => CFC.sqrt S *ᵥ g) =
      fun g => ∑ k, CFC.sqrt S i k * g k := by
    funext g; simp [Matrix.mulVec, dotProduct]
  rw [this]
  exact integrable_finsetSum _ fun k _ => (integrable_coord k).const_mul _
lemma integrable_fst_coord {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Integrable (fun z : RVec m × RVec m => z.1 i) (gaussianPair S T) :=
  (measurePreserving_fst (μ := gaussian m S) (ν := gaussian m T)).integrable_comp_of_integrable
    (integrable_gcoord S i)
lemma integrable_snd_coord {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Integrable (fun z : RVec m × RVec m => z.2 i) (gaussianPair S T) :=
  (measurePreserving_snd (μ := gaussian m S) (ν := gaussian m T)).integrable_comp_of_integrable
    (integrable_gcoord T i)
lemma coordDeriv_comp_affine {m : ℕ} (g : RVec m → ℝ) (hg : Differentiable ℝ g) (s : ℝ)
    (c : RVec m) (j : Fin m) (x : RVec m) :
    coordDeriv (fun x => g (s • x + c)) j x = s * coordDeriv g j (s • x + c) := by
  unfold coordDeriv
  have hin : HasFDerivAt (fun x : RVec m => s • x + c) (s • ContinuousLinearMap.id ℝ (RVec m)) x :=
    ((hasFDerivAt_id x).const_smul s).add_const c
  have h := ((hg _).hasFDerivAt.comp x hin).fderiv
  simp only [Function.comp_def] at h
  rw [h]
  simp
lemma hasDerivAt_interp {m : ℕ} (z : RVec m × RVec m) {u : ℝ} (hu : 0 < u ∧ u < 1) :
    HasDerivAt (fun u => interpolate u z)
      ((1 / (2 * Real.sqrt u)) • z.1 - (1 / (2 * Real.sqrt (1 - u))) • z.2) u := by
  unfold interpolate
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu.1.ne'
  have h2 : HasDerivAt (fun u => Real.sqrt (1 - u)) (1 / (2 * Real.sqrt (1 - u)) * (-1)) u := by
    have := (Real.hasDerivAt_sqrt (sub_pos.2 hu.2).ne').comp u ((hasDerivAt_id u).const_sub 1)
    simp only [Function.comp_def] at this
    convert this using 1
  refine ((h1.smul_const z.1).add (h2.smul_const z.2)).congr_deriv ?_
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring
instance {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) : IsProbabilityMeasure (gaussianPair S T) := by
  unfold gaussianPair; infer_instance
lemma contDiff_coordDeriv {m : ℕ} {Q : RVec m → ℝ} {n : WithTop ℕ∞} (hQ : ContDiff ℝ (n + 1) Q)
    (j : Fin m) : ContDiff ℝ n (coordDeriv Q j) := by
  unfold coordDeriv
  exact (hQ.fderiv_right le_rfl).clm_apply contDiff_const
lemma c1_of_c2 {m : ℕ} {Q : RVec m → ℝ} (hQ : ContDiff ℝ 2 Q) (j : Fin m) :
    ContDiff ℝ 1 (coordDeriv Q j) :=
  contDiff_coordDeriv (n := 1) (hQ.of_le (by norm_num)) j
lemma continuous_partial₂ {m : ℕ} {Q : RVec m → ℝ} (hQ : ContDiff ℝ 2 Q) (k j : Fin m) :
    Continuous (partial₂ Q k j) :=
  (contDiff_coordDeriv (n := 0) ((c1_of_c2 hQ j).of_le (by norm_num)) k).continuous
lemma continuous_interp {m : ℕ} (s r : ℝ) :
    Continuous (fun z : RVec m × RVec m => s • z.1 + r • z.2) := by fun_prop
lemma integrable_bdd {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) (f : RVec m × RVec m → ℝ)
    (hf : Continuous f) (C : ℝ) (hC : ∀ z, |f z| ≤ C) : Integrable f (gaussianPair S T) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hC z)
lemma abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b); rwa [abs_neg, ← sub_eq_add_neg] at this
lemma stein_fst {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ) (hZ : covZ.PosSemidef)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 C2 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (h2 : ∀ i j x, |partial₂ Q i j x| ≤ C2)
    (s r : ℝ) (j : Fin m) :
    ∫ z, z.1 j * coordDeriv Q j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) =
      s * ∑ k, covZ j k * ∫ z, partial₂ Q k j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) := by
  have hc1 := c1_of_c2 hQ j
  have hint : Integrable (fun z : RVec m × RVec m => z.1 j * coordDeriv Q j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := by
    refine ((integrable_fst_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_fst).mul
        (hc1.continuous.comp (continuous_interp s r))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _)
  have hintP : ∀ k, Integrable (fun z : RVec m × RVec m => partial₂ Q k j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := fun k =>
    integrable_bdd covZ covD _ ((continuous_partial₂ hQ k j).comp (continuous_interp s r)) C2
      fun z => h2 _ _ _
  have hinner : ∀ y : RVec m, ∫ x, x j * coordDeriv Q j (s • x + r • y) ∂(gaussian m covZ) =
      s * ∑ k, covZ j k * ∫ x, partial₂ Q k j (s • x + r • y) ∂(gaussian m covZ) := by
    intro y
    have hfC : ContDiff ℝ 1 (fun x : RVec m => coordDeriv Q j (s • x + r • y)) :=
      hc1.comp (by fun_prop)
    have hder : ∀ k x, coordDeriv (fun x : RVec m => coordDeriv Q j (s • x + r • y)) k x =
        s * partial₂ Q k j (s • x + r • y) :=
      fun k x => coordDeriv_comp_affine _ (hc1.differentiable (by norm_num)) s _ k x
    rw [stein covZ hZ _ hfC (|s| * C2) (fun k x => by
      rw [hder, abs_mul]; exact mul_le_mul_of_nonneg_left (h2 _ _ _) (abs_nonneg _)) j]
    simp_rw [hder, integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold gaussianPair at hint hintP ⊢
  rw [integral_prod_symm _ hint]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ =>
    ((hintP k).integral_prod_right).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_prod_symm _ (hintP k)]
lemma stein_snd {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ) (hD : covD.PosSemidef)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 C2 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (h2 : ∀ i j x, |partial₂ Q i j x| ≤ C2)
    (s r : ℝ) (j : Fin m) :
    ∫ z, z.2 j * coordDeriv Q j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) =
      r * ∑ k, covD j k * ∫ z, partial₂ Q k j (s • z.1 + r • z.2) ∂(gaussianPair covZ covD) := by
  have hc1 := c1_of_c2 hQ j
  have hint : Integrable (fun z : RVec m × RVec m => z.2 j * coordDeriv Q j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := by
    refine ((integrable_snd_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_snd).mul
        (hc1.continuous.comp (continuous_interp s r))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _)
  have hintP : ∀ k, Integrable (fun z : RVec m × RVec m => partial₂ Q k j (s • z.1 + r • z.2))
      (gaussianPair covZ covD) := fun k =>
    integrable_bdd covZ covD _ ((continuous_partial₂ hQ k j).comp (continuous_interp s r)) C2
      fun z => h2 _ _ _
  have hinner : ∀ x : RVec m, ∫ y, y j * coordDeriv Q j (s • x + r • y) ∂(gaussian m covD) =
      r * ∑ k, covD j k * ∫ y, partial₂ Q k j (s • x + r • y) ∂(gaussian m covD) := by
    intro x
    have hfC : ContDiff ℝ 1 (fun y : RVec m => coordDeriv Q j (s • x + r • y)) :=
      hc1.comp (by fun_prop)
    have hder : ∀ k y, coordDeriv (fun y : RVec m => coordDeriv Q j (s • x + r • y)) k y =
        r * partial₂ Q k j (s • x + r • y) := by
      intro k y
      have := coordDeriv_comp_affine _ (hc1.differentiable (by norm_num)) r (s • x) k y
      rw [show (fun y : RVec m => coordDeriv Q j (s • x + r • y)) =
        fun y => coordDeriv Q j (r • y + s • x) from funext fun y => by rw [add_comm], this,
        add_comm]
      rfl
    rw [stein covD hD _ hfC (|r| * C2) (fun k y => by
      rw [hder, abs_mul]; exact mul_le_mul_of_nonneg_left (h2 _ _ _) (abs_nonneg _)) j]
    simp_rw [hder, integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold gaussianPair at hint hintP ⊢
  rw [integral_prod _ hint]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ =>
    ((hintP k).integral_prod_left).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_prod _ (hintP k)]
lemma deriv_under {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (t : ℝ) (ht : 0 < t ∧ t < 1) :
    HasDerivAt (fun u => ∫ z, Q (interpolate u z) ∂(gaussianPair covZ covD))
      (∫ z, ∑ j, ((1 / (2 * Real.sqrt t)) * z.1 j - (1 / (2 * Real.sqrt (1 - t))) * z.2 j) *
        coordDeriv Q j (interpolate t z) ∂(gaussianPair covZ covD)) t := by
  have hC1 : ∀ j : Fin m, 0 ≤ C1 := fun j => (abs_nonneg _).trans (h1 j 0)
  have hmC : 0 ≤ (m : ℝ) * C1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (hC1 ⟨0, h⟩)
  have hcd : ∀ j, Continuous (coordDeriv Q j) := fun j => (c1_of_c2 hQ j).continuous
  have hci : ∀ u, Continuous (fun z : RVec m × RVec m => interpolate u z) := fun u => by
    unfold interpolate; fun_prop
  have hs : Set.Ioo (t/2) ((1+t)/2) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hpos1 : 0 < Real.sqrt (t/2) := Real.sqrt_pos.2 (by linarith)
  have hpos2 : 0 < Real.sqrt ((1-t)/2) := Real.sqrt_pos.2 (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianPair covZ covD)
    (F := fun u z => Q (interpolate u z))
    (F' := fun u z => ∑ j, ((1 / (2 * Real.sqrt u)) * z.1 j -
        (1 / (2 * Real.sqrt (1 - u))) * z.2 j) * coordDeriv Q j (interpolate u z))
    (bound := fun z => ∑ j, ((1 / (2 * Real.sqrt (t/2))) * |z.1 j| +
        (1 / (2 * Real.sqrt ((1-t)/2))) * |z.2 j|) * C1) hs
    (Filter.Eventually.of_forall fun u => (hQ.continuous.comp (hci u)).aestronglyMeasurable)
    ?_ ?_ ?_ ?_ ?_).2
  · have hlg := linear_growth Q (hQ.differentiable (by norm_num)) C1 h1
    refine ((integrable_const (|Q 0|)).add ((integrable_finsetSum Finset.univ fun j _ =>
      ((integrable_fst_coord covZ covD j).abs.add
        (integrable_snd_coord covZ covD j).abs)).const_mul ((m:ℝ) * C1))).mono'
      (hQ.continuous.comp (hci t)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (hlg _).trans ?_
    simp only [Pi.add_apply]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hmC)
    have hst : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt (show t ≤ 1 by linarith)
    have hst' : Real.sqrt (1-t) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1 - t ≤ 1 by linarith)
    simp only [interpolate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have := mul_le_mul_of_nonneg_right hst (abs_nonneg (z.1 j))
    have := mul_le_mul_of_nonneg_right hst' (abs_nonneg (z.2 j))
    linarith
  · exact (continuous_finsetSum _ fun j _ =>
      ((continuous_const.mul ((continuous_apply j).comp continuous_fst)).sub
        (continuous_const.mul ((continuous_apply j).comp continuous_snd))).mul
        ((hcd j).comp (hci t))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z u hu => ?_
    have hu1 : t/2 ≤ u := hu.1.le
    have hu2 : (1-t)/2 ≤ 1 - u := by linarith [hu.2]
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul ?_ (h1 _ _) (abs_nonneg _) (by positivity)
    have ha : 1 / (2 * Real.sqrt u) ≤ 1 / (2 * Real.sqrt (t/2)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hb : 1 / (2 * Real.sqrt (1-u)) ≤ 1 / (2 * Real.sqrt ((1-t)/2)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    refine (abs_sub_le' _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * Real.sqrt u)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * Real.sqrt (1-u)))]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  · exact integrable_finsetSum Finset.univ fun j _ =>
      (((integrable_fst_coord covZ covD j).abs.const_mul _).add
        ((integrable_snd_coord covZ covD j).abs.const_mul _)).mul_const _
  · refine Filter.Eventually.of_forall fun z u hu => ?_
    have hu' : 0 < u ∧ u < 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h := ((hQ.differentiable (by norm_num)) (interpolate u z)).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_interp z hu')
    refine h.congr_deriv ?_
    rw [clm_apply_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coordDeriv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
theorem smart_path {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ) (hZ : covZ.PosSemidef)
    (hD : covD.PosSemidef) (Q : RVec m → ℝ) (hQ : ContDiff ℝ 2 Q) (C1 C2 : ℝ)
    (h1 : ∀ i x, |coordDeriv Q i x| ≤ C1) (h2 : ∀ i j x, |partial₂ Q i j x| ≤ C2)
    (t : ℝ) (ht : 0 < t ∧ t < 1) :
    HasDerivAt (fun u => ∫ z, Q (interpolate u z) ∂(gaussianPair covZ covD))
      ((1:ℝ)/2 * ∑ i, ∑ j, (covZ i j - covD i j) *
        (∫ z, partial₂ Q i j (interpolate t z) ∂(gaussianPair covZ covD))) t := by
  refine (deriv_under covZ covD Q hQ C1 h1 t ht).congr_deriv ?_
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hsq' : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.2 (by linarith)
  have hcd : ∀ j, Continuous (coordDeriv Q j) := fun j => (c1_of_c2 hQ j).continuous
  have hci : Continuous (fun z : RVec m × RVec m => interpolate t z) := by
    unfold interpolate; fun_prop
  have hint1 : ∀ j, Integrable (fun z : RVec m × RVec m =>
      z.1 j * coordDeriv Q j (interpolate t z)) (gaussianPair covZ covD) := fun j =>
    ((integrable_fst_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_fst).mul ((hcd j).comp hci)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _))
  have hint2 : ∀ j, Integrable (fun z : RVec m × RVec m =>
      z.2 j * coordDeriv Q j (interpolate t z)) (gaussianPair covZ covD) := fun j =>
    ((integrable_snd_coord covZ covD j).abs.mul_const C1).mono'
      (((continuous_apply j).comp continuous_snd).mul ((hcd j).comp hci)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (h1 _ _) (abs_nonneg _))
  have hsplit : ∀ z : RVec m × RVec m,
      (∑ j, ((1 / (2 * Real.sqrt t)) * z.1 j - (1 / (2 * Real.sqrt (1 - t))) * z.2 j) *
        coordDeriv Q j (interpolate t z)) =
      ∑ j, ((1 / (2 * Real.sqrt t)) * (z.1 j * coordDeriv Q j (interpolate t z)) -
        (1 / (2 * Real.sqrt (1 - t))) * (z.2 j * coordDeriv Q j (interpolate t z))) :=
    fun z => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsplit]
  have e1 : ∀ j, ∫ z, z.1 j * coordDeriv Q j (interpolate t z) ∂(gaussianPair covZ covD) =
      Real.sqrt t * ∑ k, covZ j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD) := fun j =>
    stein_fst covZ covD hZ Q hQ C1 C2 h1 h2 (Real.sqrt t) (Real.sqrt (1 - t)) j
  have e2 : ∀ j, ∫ z, z.2 j * coordDeriv Q j (interpolate t z) ∂(gaussianPair covZ covD) =
      Real.sqrt (1 - t) * ∑ k, covD j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD) := fun j =>
    stein_snd covZ covD hD Q hQ C1 C2 h1 h2 (Real.sqrt t) (Real.sqrt (1 - t)) j
  have hint3 : ∀ j ∈ Finset.univ, Integrable (fun z : RVec m × RVec m =>
      (1 / (2 * Real.sqrt t)) * (z.1 j * coordDeriv Q j (interpolate t z)) -
        (1 / (2 * Real.sqrt (1 - t))) * (z.2 j * coordDeriv Q j (interpolate t z)))
      (gaussianPair covZ covD) := fun j _ => ((hint1 j).const_mul _).sub ((hint2 j).const_mul _)
  have e3 : ∀ j, ∫ z, ((1 / (2 * Real.sqrt t)) * (z.1 j * coordDeriv Q j (interpolate t z)) -
        (1 / (2 * Real.sqrt (1 - t))) * (z.2 j * coordDeriv Q j (interpolate t z)))
        ∂(gaussianPair covZ covD) =
      (1 / (2 * Real.sqrt t)) * (Real.sqrt t * ∑ k, covZ j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD)) -
      (1 / (2 * Real.sqrt (1 - t))) * (Real.sqrt (1 - t) * ∑ k, covD j k *
        ∫ z, partial₂ Q k j (interpolate t z) ∂(gaussianPair covZ covD)) := fun j => by
    rw [integral_sub ((hint1 j).const_mul _) ((hint2 j).const_mul _), integral_const_mul,
      integral_const_mul, e1, e2]
  refine ((integral_finsetSum _ hint3).trans (Finset.sum_congr rfl fun j _ => e3 j)).trans ?_
  have hsym : ∀ i j, covZ i j = covZ j i := fun i j => by simpa using hZ.isHermitian.apply j i
  have hsymD : ∀ i j, covD i j = covD j i := fun i j => by simpa using hD.isHermitian.apply j i
  have c1 : 1 / (2 * Real.sqrt t) * Real.sqrt t = 1 / 2 := by field_simp
  have c2 : 1 / (2 * Real.sqrt (1 - t)) * Real.sqrt (1 - t) = 1 / 2 := by field_simp
  rw [Finset.sum_comm (f := fun i j => (covZ i j - covD i j) *
    ∫ z, partial₂ Q i j (interpolate t z) ∂(gaussianPair covZ covD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, c1, c2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsym j k, hsymD j k]; ring
lemma partial₂_eq {m : ℕ} {Q : RVec m → ℝ} (hQ : ContDiff ℝ 2 Q) (i j : Fin m) (x : RVec m) :
    partial₂ Q i j x = fderiv ℝ (fderiv ℝ Q) x (Pi.single i 1) (Pi.single j 1) := by
  unfold partial₂ coordDeriv
  have hd : Differentiable ℝ (fderiv ℝ Q) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp
theorem lemma_4_1_core {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ)
    (hZ : covZ.PosSemidef) (hD : covD.PosSemidef)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    (hbounded : ∀ k : ℕ, 0 < k → ∀ v : Fin k → Fin m,
      ∃ B : ℝ, ∀ x : RVec m,
        |(iteratedFDeriv ℝ k Q x) (fun j => Pi.single (v j) 1)| ≤ B)
    (t : ℝ) (ht : 0 < t ∧ t < 1) :
    HasDerivAt (fun u : ℝ => ∫ z, Q (interpolate u z) ∂(gaussianPair covZ covD))
      ((1:ℝ)/2 * ∑ i, ∑ j, (covZ i j - covD i j) *
        (∫ z, partial₂ Q i j (interpolate t z) ∂(gaussianPair covZ covD))) t := by
  have hQ2 : ContDiff ℝ 2 Q := hQ.of_le (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  choose B1 hB1 using fun i : Fin m => hbounded 1 one_pos (fun _ => i)
  choose B2 hB2 using fun p : Fin m × Fin m => hbounded 2 two_pos ![p.1, p.2]
  refine smart_path covZ covD hZ hD Q hQ2 (∑ i, |B1 i|) (∑ p, |B2 p|) (fun i x => ?_)
    (fun i j x => ?_) t ht
  · have h := hB1 i x
    rw [iteratedFDeriv_one_apply] at h
    exact h.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B1 i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  · have h := hB2 (i, j) x
    rw [iteratedFDeriv_two_apply] at h
    rw [partial₂_eq hQ2]
    exact h.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun p => |B2 p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))))
end BQPNotInIP.OracleSep.SP
open BQPNotInIP.OracleSep
theorem solution {m : ℕ} (covZ covD : Matrix (Fin m) (Fin m) ℝ)
    (hZ : covZ.PosSemidef) (hD : covD.PosSemidef)
    (Q : RVec m → ℝ) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    (hbounded : ∀ k : ℕ, 0 < k → ∀ v : Fin k → Fin m,
      ∃ B : ℝ, ∀ x : RVec m,
        |(iteratedFDeriv ℝ k Q x) (fun j => Pi.single (v j) 1)| ≤ B)
    (t : ℝ) (ht : 0 < t ∧ t < 1) :
    HasDerivAt (fun u : ℝ => ∫ z, Q (interpolate u z) ∂(gaussianPair covZ covD))
      ((1:ℝ)/2 * ∑ i, ∑ j, (covZ i j - covD i j) *
        (∫ z, partial₂ Q i j (interpolate t z) ∂(gaussianPair covZ covD))) t :=
  BQPNotInIP.OracleSep.SP.lemma_4_1_core covZ covD hZ hD Q hQ hbounded t ht
