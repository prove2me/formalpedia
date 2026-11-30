-- Prove2me | solution 1 for SeveralComplexVariables.hasSum_polydiscCauchySeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:06.719604+00:00
-- url     : https://prove2.me/submissions/72b4fbaf-7dba-4f56-9b90-fa8e813c2a4a

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_4e.hex_a7.Thm_SeveralComplexVariables_hasSum_pi_geometric
public import Theorems.hex_74.hex_12.Thm_SeveralComplexVariables_polydiscCauchySeries_apply
public import Theorems.hex_63.hex_a0.Thm_SeveralComplexVariables_hasSum_torusIntegral_of_uniform
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_58.hex_ee.Thm_SeveralComplexVariables_continuous_torusMap
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_5c.hex_41.Thm_SeveralComplexVariables_polydisc_cauchy
public import Theorems.hex_4a.hex_e7.Thm_SeveralComplexVariables_torusMap_coord_norm
public import Theorems.hex_b8.hex_c2.Thm_SeveralComplexVariables_torusMap_mem_closedPolydisc
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


section
@[expose] public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
namespace SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
private lemma hasSum_antidiagonalTuple_geometric {K : Type*} [NormedField K] [CompleteSpace K]
    {d : ℕ} (x : Fin d → K)
    (hx : ∀ i, ‖x i‖ < 1) :
    HasSum (fun n : ℕ => ∑ m ∈ Finset.Nat.antidiagonalTuple d n, ∏ i, x i ^ m i)
      (∏ i, (1 - x i)⁻¹) := by
  have h := hasSum_pi_geometric x hx
  let e := Finset.Nat.sigmaAntidiagonalTupleEquivTuple d
  have he0 : HasSum
      ((fun m : Fin d → ℕ => ∏ i, x i ^ m i) ∘ e)
      (∏ i, (1 - x i)⁻¹) := e.hasSum_iff.mpr h
  have he : HasSum
      (fun p : Σ n, Finset.Nat.antidiagonalTuple d n =>
        ∏ i, x i ^ (p.2 : Fin d → ℕ) i)
      (∏ i, (1 - x i)⁻¹) := by
    convert he0 using 1
    · ext p
      rfl
  have hfin : ∀ n, HasSum
      (fun m : Finset.Nat.antidiagonalTuple d n => ∏ i, x i ^ (m : Fin d → ℕ) i)
      (∑ m ∈ Finset.Nat.antidiagonalTuple d n, ∏ i, x i ^ m i) := by
    intro n
    rw [← Finset.sum_finset_coe]
    exact hasSum_fintype (f := fun m : Finset.Nat.antidiagonalTuple d n =>
      ∏ i, x i ^ (m : Fin d → ℕ) i)
  exact he.sigma hfin
private lemma hasSum_polydiscCauchyKernel {d : ℕ} {z c h : Fin d → ℂ}
    (hz : ∀ i, z i ≠ c i) (hh : ∀ i, ‖h i‖ < ‖z i - c i‖) :
    HasSum (fun n : ℕ => ∑ m : Finset.Nat.antidiagonalTuple d n,
        (∏ i, h i ^ (m : Fin d → ℕ) i) *
          ∏ i, (z i - c i)⁻¹ ^ ((m : Fin d → ℕ) i + 1))
      (∏ i, (z i - (c + h) i)⁻¹) := by
  have hx : ∀ i, ‖h i / (z i - c i)‖ < 1 := by
    intro i
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)))]
    exact hh i
  have hs := (hasSum_antidiagonalTuple_geometric
    (fun i => h i / (z i - c i)) hx).mul_right (∏ i, (z i - c i)⁻¹)
  have hterm : (fun n : ℕ => ∑ m : Finset.Nat.antidiagonalTuple d n,
        (∏ i, h i ^ (m : Fin d → ℕ) i) *
          ∏ i, (z i - c i)⁻¹ ^ ((m : Fin d → ℕ) i + 1)) =
      fun n => (∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, (h i / (z i - c i)) ^ (m : Fin d → ℕ) i) *
          ∏ i, (z i - c i)⁻¹ := by
    funext n
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_succ, div_pow, inv_pow]
    field_simp [sub_ne_zero.mpr (hz i)]
  have hconst : (∏ i, (z i - (c + h) i)⁻¹) =
      (∏ i, (1 - h i / (z i - c i))⁻¹) * ∏ i, (z i - c i)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hzi : z i - c i ≠ 0 := sub_ne_zero.mpr (hz i)
    have hzih : z i - (c + h) i ≠ 0 := by
      intro heq
      have : z i - c i = h i := by
        calc
          z i - c i = (c + h) i - c i := by rw [sub_eq_zero.mp heq]
          _ = h i := by simp [Pi.add_apply]
      have hi := hh i
      rw [this] at hi
      exact (lt_irrefl _ hi)
    simp only [Pi.add_apply]
    field_simp [hzi, hzih]
    ring
  have hsource : (fun n => (∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, (h i / (z i - c i)) ^ (m : Fin d → ℕ) i) *
          ∏ i, (z i - c i)⁻¹) =
      fun n => (∑ m ∈ Finset.Nat.antidiagonalTuple d n,
        ∏ i, (h i / (z i - c i)) ^ m i) * ∏ i, (z i - c i)⁻¹ := by
    funext n
    exact congrArg (fun v => v * ∏ i, (z i - c i)⁻¹)
      (Finset.sum_finset_coe
        (fun m : Fin d → ℕ => ∏ i, (h i / (z i - c i)) ^ m i)
        (Finset.Nat.antidiagonalTuple d n))
  rw [hterm, hsource, hconst]
  exact hs
omit [CompleteSpace E] in
private lemma torusIntegral_fintype_sum {d : ℕ} {α : Type*} [Fintype α]
    {F : α → (Fin d → ℂ) → E} {c : Fin d → ℂ} {R : Fin d → ℝ}
    (hF : ∀ a, TorusIntegrable (F a) c R) :
    torusIntegral (fun z => ∑ a, F a z) c R = ∑ a, torusIntegral (F a) c R := by
  simp only [torusIntegral, Finset.smul_sum]
  exact integral_finsetSum _ fun a _ => (hF a).function_integrable
omit [CompleteSpace E] in
private lemma torusIntegrable_polydiscCauchySummand {d : ℕ}
    {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R)) (m : Fin d → ℕ) :
    TorusIntegrable (fun z => ((∏ i, h i ^ m i) *
      ∏ i, (z i - c i)⁻¹ ^ (m i + 1)) • f z) c (fun _ => R) := by
  have hfθ : ContinuousOn (fun θ => f (torusMap c (fun _ => R) θ))
      (Icc (0 : Fin d → ℝ) fun _ => 2 * π) :=
    hfc.comp (continuous_torusMap c R).continuousOn
      (fun θ _ => torusMap_mem_closedPolydisc hR.le θ)
  have hscalar : ContinuousOn (fun θ : Fin d → ℝ =>
      (∏ i, h i ^ m i) *
        ∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^ (m i + 1))
      (Icc (0 : Fin d → ℝ) fun _ => 2 * π) := by
    refine continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
    refine (((((continuous_apply i).comp (continuous_torusMap c R)).continuousOn).sub
      continuousOn_const).inv₀ ?_).pow _
    intro θ _
    apply sub_ne_zero.mpr
    intro heq
    have := torusMap_coord_norm (c := c) hR.le θ i
    have heq' : torusMap c (fun _ => R) θ i = c i := by
      simpa only [Function.comp_apply] using heq
    rw [heq', sub_self, norm_zero] at this
    exact hR.ne' this.symm
  exact (hscalar.smul hfθ).integrableOn_compact isCompact_Icc
omit [CompleteSpace E] in
private lemma torusIntegrable_polydiscCauchyTerm {d n : ℕ}
    {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R)) :
    TorusIntegrable (polydiscCauchyTerm f c h n) c (fun _ => R) := by
  have hfθ : ContinuousOn (fun θ => f (torusMap c (fun _ => R) θ))
      (Icc (0 : Fin d → ℝ) fun _ => 2 * π) :=
    hfc.comp (continuous_torusMap c R).continuousOn
      (fun θ _ => torusMap_mem_closedPolydisc hR.le θ)
  have hscalar : ContinuousOn (fun θ : Fin d → ℝ =>
      ∑ m : Finset.Nat.antidiagonalTuple d n,
        (∏ i, h i ^ (m : Fin d → ℕ) i) *
          ∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^
            ((m : Fin d → ℕ) i + 1))
      (Icc (0 : Fin d → ℝ) fun _ => 2 * π) := by
    refine continuousOn_finsetSum _ fun m _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
    refine (((((continuous_apply i).comp (continuous_torusMap c R)).continuousOn).sub
      continuousOn_const).inv₀ ?_).pow _
    intro θ _
    apply sub_ne_zero.mpr
    intro heq
    have := torusMap_coord_norm (c := c) hR.le θ i
    have heq' : torusMap c (fun _ => R) θ i = c i := by
      simpa only [Function.comp_apply] using heq
    rw [heq', sub_self, norm_zero] at this
    exact hR.ne' this.symm
  exact (hscalar.smul hfθ).integrableOn_compact isCompact_Icc
omit [CompleteSpace E] in
private lemma norm_polydiscCauchyTerm_le {d n : ℕ} {f : (Fin d → ℂ) → E}
    {c h : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) (θ : Fin d → ℝ) :
    ‖polydiscCauchyTerm f c h n (torusMap c (fun _ => R) θ)‖ ≤
      (M * R⁻¹ ^ d) * ∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, (‖h i‖ * R⁻¹) ^ (m : Fin d → ℕ) i := by
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans (hM c (by
    intro i _
    simp [mem_closedBall, dist_self, hR.le]))
  rw [polydiscCauchyTerm, norm_smul]
  calc
    ‖∑ m : Finset.Nat.antidiagonalTuple d n,
        (∏ i, h i ^ (m : Fin d → ℕ) i) *
          ∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^
            ((m : Fin d → ℕ) i + 1)‖ *
          ‖f (torusMap c (fun _ => R) θ)‖
        ≤ (∑ m : Finset.Nat.antidiagonalTuple d n,
            ‖(∏ i, h i ^ (m : Fin d → ℕ) i) *
              ∏ i, (torusMap c (fun _ => R) θ i - c i)⁻¹ ^
                ((m : Fin d → ℕ) i + 1)‖) * M := by
          gcongr
          · exact norm_sum_le _ _
          · exact hM _ (torusMap_mem_closedPolydisc hR.le θ)
    _ = (M * R⁻¹ ^ d) * ∑ m : Finset.Nat.antidiagonalTuple d n,
          ∏ i, (‖h i‖ * R⁻¹) ^ (m : Fin d → ℕ) i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        simp only [norm_mul, norm_prod, norm_pow, norm_inv,
          torusMap_coord_norm hR.le]
        simp_rw [pow_succ, mul_pow]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        ring
omit [CompleteSpace E] in
private lemma polydiscCauchySeries_apply_eq_torusIntegral {d n : ℕ}
    {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R)) :
    polydiscCauchySeries f c R n (fun _ => h) =
      ((2 * π * I : ℂ) ^ d)⁻¹ •
        torusIntegral (polydiscCauchyTerm f c h n) c (fun _ => R) := by
  let A : ℂ := ((2 * π * I : ℂ) ^ d)⁻¹
  let a : Finset.Nat.antidiagonalTuple d n → ℂ :=
    fun m => ∏ i, h i ^ (m : Fin d → ℕ) i
  let K : Finset.Nat.antidiagonalTuple d n → (Fin d → ℂ) → E :=
    fun m z => (∏ i, (z i - c i)⁻¹ ^ ((m : Fin d → ℕ) i + 1)) • f z
  rw [polydiscCauchySeries_apply]
  simp only [polydiscCauchyCoeff]
  change (∑ m, a m • (A • torusIntegral (K m) c (fun _ => R))) =
    A • torusIntegral (polydiscCauchyTerm f c h n) c (fun _ => R)
  have hInt : ∀ m, TorusIntegrable (fun z => a m • K m z) c (fun _ => R) := by
    intro m
    simpa only [a, K, smul_smul] using
      (torusIntegrable_polydiscCauchySummand (f := f) (c := c) (h := h) hR hfc
        (m : Fin d → ℕ))
  calc
    (∑ m, a m • (A • torusIntegral (K m) c (fun _ => R))) =
        A • ∑ m, a m • torusIntegral (K m) c (fun _ => R) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp only [smul_smul]
      rw [mul_comm]
    _ = A • ∑ m, torusIntegral (fun z => a m • K m z) c (fun _ => R) := by
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      exact (torusIntegral_smul (a m) (K m) c (fun _ => R)).symm
    _ = A • torusIntegral (fun z => ∑ m, a m • K m z) c (fun _ => R) := by
      rw [torusIntegral_fintype_sum hInt]
    _ = A • torusIntegral (polydiscCauchyTerm f c h n) c (fun _ => R) := by
      congr 2
      funext z
      rw [polydiscCauchyTerm, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro m _
      simp only [a, K, smul_smul]
omit [CompleteSpace E] in
private lemma hasSum_polydiscCauchySeries_integral {d : ℕ}
    {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hh : ∀ i, ‖h i‖ < R) (hfc : ContinuousOn f (closedPolydisc c R))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    HasSum (fun n => polydiscCauchySeries f c R n (fun _ => h))
      (((2 * π * I : ℂ) ^ d)⁻¹ • torusIntegral
        (fun z => (∏ i, (z i - (c + h) i)⁻¹) • f z) c (fun _ => R)) := by
  let q : Fin d → ℝ := fun i => ‖h i‖ * R⁻¹
  let a : ℕ → ℝ := fun n => (M * R⁻¹ ^ d) *
    ∑ m : Finset.Nat.antidiagonalTuple d n,
      ∏ i, q i ^ (m : Fin d → ℕ) i
  have hq0 : ∀ i, 0 ≤ q i := fun i => mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hR.le)
  have hq1 : ∀ i, ‖q i‖ < 1 := by
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hq0 i)]
    simp only [q]
    rw [← div_eq_mul_inv, div_lt_one hR]
    exact hh i
  have hgeom : Summable fun n =>
      ∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, q i ^ (m : Fin d → ℕ) i := by
    exact (hasSum_antidiagonalTuple_geometric q hq1).summable.congr fun n =>
      (Finset.sum_finset_coe
        (fun m : Fin d → ℕ => ∏ i, q i ^ m i)
        (Finset.Nat.antidiagonalTuple d n)).symm
  have ha : Summable a := by
    change Summable fun n => (M * R⁻¹ ^ d) *
      ∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, q i ^ (m : Fin d → ℕ) i
    exact hgeom.mul_left (M * R⁻¹ ^ d)
  have ht := hasSum_torusIntegral_of_uniform (E := E)
    (g := fun z => (∏ i, (z i - (c + h) i)⁻¹) • f z) ha
    (fun n => torusIntegrable_polydiscCauchyTerm hR hfc)
    (fun n θ => by
      simpa [a, q] using norm_polydiscCauchyTerm_le hR hM θ)
    (fun θ => by
      have hz : ∀ i, torusMap c (fun _ => R) θ i ≠ c i := by
        intro i heq
        have := torusMap_coord_norm (c := c) hR.le θ i
        rw [heq, sub_self, norm_zero] at this
        exact hR.ne' this.symm
      have hk := hasSum_polydiscCauchyKernel
        (z := torusMap c (fun _ => R) θ) (c := c) (h := h) hz (fun i => by
          rw [torusMap_coord_norm (c := c) hR.le θ i]
          exact hh i)
      simpa [polydiscCauchyTerm] using
        hk.smul_const (f (torusMap c (fun _ => R) θ)))
  have hs := ht.const_smul (((2 * π * I : ℂ) ^ d)⁻¹)
  simpa only [polydiscCauchySeries_apply_eq_torusIntegral hR hfc] using hs
end SeveralComplexVariables
end
end

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {d : ℕ}
    {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hh : ∀ i, ‖h i‖ < R) (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    HasSum (fun n => polydiscCauchySeries f c R n (fun _ => h)) (f (c + h)) := by
  have H := hasSum_polydiscCauchySeries_integral hR hh hfc hM
  rwa [polydisc_cauchy hR (fun i => by simpa using hh i) hfc hfa] at H
end SeveralComplexVariables
