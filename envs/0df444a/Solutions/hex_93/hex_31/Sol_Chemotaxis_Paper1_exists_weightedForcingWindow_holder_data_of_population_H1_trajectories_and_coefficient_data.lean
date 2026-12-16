-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_coefficient_data
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:14:48.120597+00:00
-- url     : https://prove2.me/submissions/7d9dd5be-2c9c-4bd1-a17b-dbb1f4822d73

import Definitions.hex_2a.hex_7a.Def_Chemotaxis_Paper1_WholeLineCauchyFluxC1Bootstrap
import Definitions.hex_f5.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuity
import Definitions.hex_6f.hex_d9.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuityNatural
import Definitions.hex_cc.hex_fa.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingHolderExact
import Definitions.hex_88.hex_5c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2History
import Definitions.hex_ab.hex_b3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityLinearSource
import Mathlib
import Theorems.hex_4b.hex_e2.Thm_Chemotaxis_Paper1_Lemma_5_3_holds
import Theorems.hex_a3.hex_ae.Thm_Chemotaxis_Paper1_correctedChemZeroCoefficient_time_modulus_le_windowConst
import Theorems.hex_5b.hex_b7.Thm_Chemotaxis_Paper1_fluxB2_time_modulus_le_windowConst
import Theorems.hex_42.hex_e9.Thm_Chemotaxis_Paper1_four_profile_secant_difference_bound_of_two_le
import Theorems.hex_55.hex_5e.Thm_Chemotaxis_Paper1_weightedSignal_sub_sq_data_of_population_modulus
import Theorems.hex_54.hex_60.Thm_Chemotaxis_Paper1_weighted_Psi_deriv_l2_bound

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
theorem Psi_sub {u v : ℝ → ℝ} {l mu : ℝ} (x : ℝ)
    (hiu : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y))
    (hiv : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt l * |x - y|) * v y)) :
    Psi (fun y => u y - v y) l mu x = Psi u l mu x - Psi v l mu x := by
  unfold Psi
  rw [show (fun y : ℝ => Real.exp (-Real.sqrt l * |x - y|) * (u y - v y)) =
    (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y -
      Real.exp (-Real.sqrt l * |x - y|) * v y) from by ext y; ring]
  rw [MeasureTheory.integral_sub hiu hiv]
  ring
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real Set
noncomputable section
theorem Psi_hasDerivAt_general {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (_hmu : 0 < mu) (hu : IsCUnifBdd u) (x : ℝ) :
    ∃ f', HasDerivAt (fun z => Psi u l mu z) f' x := by
  exact ⟨_, (hasDerivAt_integral_exp_neg_mul_abs_sub_general
    (Real.sqrt_pos.mpr hl) hu x).const_mul (mu / (2 * Real.sqrt l))⟩
theorem Psi_differentiable {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    Differentiable ℝ (fun z => Psi u l mu z) := by
  intro x
  obtain ⟨f', hf'⟩ := Psi_hasDerivAt_general hl hmu hu x
  exact hf'.differentiableAt
theorem Psi_continuous {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    Continuous (fun z => Psi u l mu z) :=
  (Psi_differentiable hl hmu hu).continuous
end
end Chemotaxis.PDE
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
lemma kernel_mul_abs_integrable_of_sq_integrable
    (K q : ℝ → ℝ) {C : ℝ}
    (hK_int : Integrable K) (hK_meas : Measurable K) (hK_nn : ∀ y, 0 ≤ K y)
    (hK_le : ∀ y, K y ≤ C)
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun y => K y * |q y|) := by
  have hKq_sq : Integrable (fun y => K y * q y ^ 2) := by
    have hraw := hq_sq.mul_bdd hK_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
        exact hK_le y)
    refine hraw.congr (Filter.Eventually.of_forall fun y => ?_)
    ring
  let f : ℝ → ℝ := fun y => Real.sqrt (K y)
  let g : ℝ → ℝ := fun y => Real.sqrt (K y) * |q y|
  have hf_sq : Integrable (fun y => f y ^ 2) := by
    refine hK_int.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [f]
    exact (Real.sq_sqrt (hK_nn y)).symm
  have hg_sq : Integrable (fun y => g y ^ 2) := by
    refine hKq_sq.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hK_nn y), sq_abs]
  have hf_mem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hf_sq
  have hg_mem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hg_sq
  have hmul : Integrable (f * g) := hf_mem.integrable_mul hg_mem
  refine hmul.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp [f, g]
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hK_nn y)]
lemma laplaceMarkovKernel_measurable (a : ℝ) :
    Measurable (Function.uncurry (laplaceMarkovKernel a)) := by
  unfold laplaceMarkovKernel Function.uncurry
  fun_prop
lemma laplaceMarkovKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    0 ≤ laplaceMarkovKernel a x y :=
  mul_nonneg (div_nonneg ha zero_le_two) (Real.exp_nonneg _)
lemma laplaceMarkovKernel_le {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    laplaceMarkovKernel a x y ≤ a / 2 := by
  unfold laplaceMarkovKernel
  have hnonpos : -a * |x - y| ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)
  have hexp : Real.exp (-a * |x - y|) ≤ 1 :=
    Real.exp_le_one_iff.mpr hnonpos
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hexp (div_nonneg ha zero_le_two)
lemma laplaceMarkovKernel_row_integrable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (laplaceMarkovKernel a x) := by
  unfold laplaceMarkovKernel
  exact (kernel_exp_neg_mul_abs_integrable ha x).const_mul (a / 2)
lemma laplaceMarkovKernel_row_mass {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y : ℝ, laplaceMarkovKernel a x y = 1 := by
  unfold laplaceMarkovKernel
  rw [integral_const_mul, integral_exp_neg_mul_abs_sub ha]
  field_simp [ne_of_gt ha]
lemma laplaceMarkovKernel_col_integrable {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun x => laplaceMarkovKernel a x y) := by
  have h := (kernel_exp_neg_mul_abs_integrable ha y).const_mul (a / 2)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [laplaceMarkovKernel]
  rw [abs_sub_comm x y]
lemma laplaceMarkovKernel_col_mass {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ x : ℝ, laplaceMarkovKernel a x y = 1 := by
  have h := laplaceMarkovKernel_row_mass ha y
  simpa [laplaceMarkovKernel, abs_sub_comm] using h
theorem laplaceMarkovKernel_l2_contraction
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable
        (fun x => (∫ y : ℝ, laplaceMarkovKernel a x y * |q y|) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, laplaceMarkovKernel a x y * |q y|) ^ 2) ≤
        ∫ y : ℝ, q y ^ 2 := by
  exact markovKernel_l2_contraction (laplaceMarkovKernel a) q
    (laplaceMarkovKernel_measurable a)
    (laplaceMarkovKernel_nonneg ha.le)
    (laplaceMarkovKernel_row_integrable ha)
    (laplaceMarkovKernel_row_mass ha)
    (laplaceMarkovKernel_col_integrable ha)
    (laplaceMarkovKernel_col_mass ha)
    hq_meas hq_sq
lemma laplaceMarkovKernel_mul_abs_integrable
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) (x : ℝ) :
    Integrable (fun y => laplaceMarkovKernel a x y * |q y|) :=
  kernel_mul_abs_integrable_of_sq_integrable
    (laplaceMarkovKernel a x) q
    (laplaceMarkovKernel_row_integrable ha x)
    ((laplaceMarkovKernel_measurable a).comp
      (measurable_const.prodMk measurable_id))
    (laplaceMarkovKernel_nonneg ha.le x)
    (laplaceMarkovKernel_le ha.le x)
    hq_meas hq_sq
/-- The pointwise power Lipschitz estimate transports the weighted `L²`
control of `u₂-u₁` to the weighted elliptic source `u₂^γ-u₁^γ`. -/
lemma weighted_power_difference_sq_integrable_and_bound
    {gamma M eta : ℝ} (hgamma : 1 ≤ gamma) (hM : 0 ≤ M)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable
      (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :
    let q := fun x => Real.exp (eta * x) * (u2 x ^ gamma - u1 x ^ gamma)
    let L := gamma * M ^ (gamma - 1)
    Integrable (fun x => q x ^ 2) ∧
      (∫ x : ℝ, q x ^ 2) ≤ L ^ 2 *
        ∫ x : ℝ, Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2 := by
  dsimp only
  let q : ℝ → ℝ :=
    fun x => Real.exp (eta * x) * (u2 x ^ gamma - u1 x ^ gamma)
  let L : ℝ := gamma * M ^ (gamma - 1)
  have hgamma_nonneg : 0 ≤ gamma := le_trans zero_le_one hgamma
  have hpow1_cont : Continuous (fun x => u1 x ^ gamma) :=
    hu1.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  have hpow2_cont : Continuous (fun x => u2 x ^ gamma) :=
    hu2.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  have hq_cont : Continuous q := by
    dsimp [q]
    have hexp_cont : Continuous (fun x : ℝ => Real.exp (eta * x)) := by
      fun_prop
    exact hexp_cont.mul (hpow2_cont.sub hpow1_cont)
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg hgamma_nonneg (Real.rpow_nonneg hM _)
  have hq_sq_eq : ∀ x,
      q x ^ 2 = Real.exp (2 * eta * x) *
        |u2 x ^ gamma - u1 x ^ gamma| ^ 2 := by
    intro x
    dsimp [q]
    rw [mul_pow,
      show Real.exp (eta * x) ^ 2 = Real.exp (eta * x + eta * x) by
        rw [pow_two, ← Real.exp_add],
      show eta * x + eta * x = 2 * eta * x by ring, sq_abs]
  have hpoint : ∀ x, q x ^ 2 ≤ L ^ 2 *
      (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) := by
    intro x
    have hs := abs_rpow_sub_rpow_le_of_mem_Icc
      hgamma hM (hu2_mem x) (hu1_mem x)
    have hs_sq : |u2 x ^ gamma - u1 x ^ gamma| ^ 2 ≤
        L ^ 2 * |u2 x - u1 x| ^ 2 := by
      have := (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg hL_nonneg (abs_nonneg _))).mpr (by simpa [L] using hs)
      simpa [mul_pow] using this
    rw [hq_sq_eq]
    have hexp_nn : 0 ≤ Real.exp (2 * eta * x) := Real.exp_nonneg _
    calc
      Real.exp (2 * eta * x) * |u2 x ^ gamma - u1 x ^ gamma| ^ 2
          ≤ Real.exp (2 * eta * x) *
              (L ^ 2 * |u2 x - u1 x| ^ 2) :=
        mul_le_mul_of_nonneg_left hs_sq hexp_nn
      _ = L ^ 2 *
          (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) := by ring
  have hdom : Integrable (fun x => L ^ 2 *
      (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :=
    hclose.const_mul (L ^ 2)
  have hq_sq_int : Integrable (fun x => q x ^ 2) := by
    refine Integrable.mono' hdom (hq_cont.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨hq_sq_int, ?_⟩
  calc
    (∫ x : ℝ, q x ^ 2) ≤
        ∫ x : ℝ, L ^ 2 *
          (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) :=
      integral_mono hq_sq_int hdom hpoint
    _ = L ^ 2 *
        ∫ x : ℝ, Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2 := by
      rw [integral_const_mul]
lemma rpow_difference_isCUnifBdd
    {gamma M : ℝ} (hgamma : 1 ≤ gamma)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M) :
    IsCUnifBdd (fun x => u2 x ^ gamma - u1 x ^ gamma) := by
  have hgamma_nonneg : 0 ≤ gamma := le_trans zero_le_one hgamma
  have hpow1_cont : Continuous (fun x => u1 x ^ gamma) :=
    hu1.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  have hpow2_cont : Continuous (fun x => u2 x ^ gamma) :=
    hu2.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  refine ⟨hpow2_cont.sub hpow1_cont, 2 * M ^ gamma, ?_⟩
  intro x
  have hp1_nn : 0 ≤ u1 x ^ gamma := Real.rpow_nonneg (hu1_mem x).1 _
  have hp2_nn : 0 ≤ u2 x ^ gamma := Real.rpow_nonneg (hu2_mem x).1 _
  have hp1_le : u1 x ^ gamma ≤ M ^ gamma :=
    Real.rpow_le_rpow (hu1_mem x).1 (hu1_mem x).2 hgamma_nonneg
  have hp2_le : u2 x ^ gamma ≤ M ^ gamma :=
    Real.rpow_le_rpow (hu2_mem x).1 (hu2_mem x).2 hgamma_nonneg
  calc
    |u2 x ^ gamma - u1 x ^ gamma| ≤
        |u2 x ^ gamma| + |u1 x ^ gamma| := abs_sub _ _
    _ = u2 x ^ gamma + u1 x ^ gamma := by
      rw [abs_of_nonneg hp2_nn, abs_of_nonneg hp1_nn]
    _ ≤ 2 * M ^ gamma := by linarith
/-- The exponential conjugation of the whole-line Green kernel is dominated
by the normalized Laplace probability kernel with residual rate `1-η`. -/
lemma weighted_laplace_kernel_pointwise_le
    {eta : ℝ} (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    (x y s : ℝ) :
    (1 / 2 : ℝ) * Real.exp (eta * x) *
        (Real.exp (-|x - y|) * |s|) ≤
      1 / (1 - eta) * laplaceMarkovKernel (1 - eta) x y *
        |Real.exp (eta * y) * s| := by
  have ha : 0 < 1 - eta := sub_pos.mpr heta_one
  have hxy : x - y ≤ |x - y| := le_abs_self _
  have heta_xy : eta * (x - y) ≤ eta * |x - y| :=
    mul_le_mul_of_nonneg_left hxy heta_nonneg
  have harg : eta * x - |x - y| ≤
      -(1 - eta) * |x - y| + eta * y := by
    linarith
  have hexp : Real.exp (eta * x - |x - y|) ≤
      Real.exp (-(1 - eta) * |x - y| + eta * y) :=
    Real.exp_le_exp.mpr harg
  calc
    (1 / 2 : ℝ) * Real.exp (eta * x) *
          (Real.exp (-|x - y|) * |s|) =
        (1 / 2 : ℝ) * Real.exp (eta * x - |x - y|) * |s| := by
      rw [show eta * x - |x - y| = eta * x + -|x - y| by ring,
        Real.exp_add]
      ring
    _ ≤ (1 / 2 : ℝ) *
          Real.exp (-(1 - eta) * |x - y| + eta * y) * |s| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by norm_num)) (abs_nonneg _)
    _ = 1 / (1 - eta) * laplaceMarkovKernel (1 - eta) x y *
          |Real.exp (eta * y) * s| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _),
        Real.exp_add]
      unfold laplaceMarkovKernel
      field_simp [ne_of_gt ha]
/-- Pointwise weighted Green-potential domination by the residual-rate
Laplace probability kernel. -/
lemma weighted_Psi_value_pointwise_le
    {eta : ℝ} (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    {s : ℝ → ℝ} (hs : IsCUnifBdd s)
    (hq_sq : Integrable
      (fun y => (Real.exp (eta * y) * s y) ^ 2)) (x : ℝ) :
    |Real.exp (eta * x) * Psi s 1 1 x| ≤
      1 / (1 - eta) *
        ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y *
          |Real.exp (eta * y) * s y| := by
  have ha : 0 < 1 - eta := sub_pos.mpr heta_one
  let q : ℝ → ℝ := fun y => Real.exp (eta * y) * s y
  have hq_meas : Measurable q := by
    dsimp [q]
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (eta * y)).mul hs.1).measurable
  have hsource_int : Integrable
      (fun y : ℝ => Real.exp (-|x - y|) * s y) := by
    simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd (l := 1) one_pos hs x)
  have hsource_abs_int : Integrable
      (fun y : ℝ => Real.exp (-|x - y|) * |s y|) := by
    have h := hsource_int.norm
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using h
  have hmarkov_int : Integrable
      (fun y => laplaceMarkovKernel (1 - eta) x y * |q y|) :=
    laplaceMarkovKernel_mul_abs_integrable ha hq_meas hq_sq x
  have hleft_int : Integrable
      (fun y => (1 / 2 : ℝ) * Real.exp (eta * x) *
        (Real.exp (-|x - y|) * |s y|)) :=
    hsource_abs_int.const_mul ((1 / 2 : ℝ) * Real.exp (eta * x))
  have hright_int : Integrable
      (fun y => 1 / (1 - eta) *
        (laplaceMarkovKernel (1 - eta) x y * |q y|)) :=
    hmarkov_int.const_mul (1 / (1 - eta))
  have habs_integral :
      |∫ y : ℝ, Real.exp (-|x - y|) * s y| ≤
        ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
    calc
      |∫ y : ℝ, Real.exp (-|x - y|) * s y| =
          ‖∫ y : ℝ, Real.exp (-|x - y|) * s y‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : ℝ, ‖Real.exp (-|x - y|) * s y‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |Real.exp (eta * x) * Psi s 1 1 x| =
        (1 / 2 : ℝ) * Real.exp (eta * x) *
          |∫ y : ℝ, Real.exp (-|x - y|) * s y| := by
      unfold Psi
      simp only [Real.sqrt_one, mul_one]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring_nf
    _ ≤ (1 / 2 : ℝ) * Real.exp (eta * x) *
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
      exact mul_le_mul_of_nonneg_left habs_integral
        (mul_nonneg (by norm_num) (Real.exp_nonneg _))
    _ = ∫ y : ℝ, (1 / 2 : ℝ) * Real.exp (eta * x) *
          (Real.exp (-|x - y|) * |s y|) := by
      rw [integral_const_mul]
    _ ≤ ∫ y : ℝ, 1 / (1 - eta) *
          (laplaceMarkovKernel (1 - eta) x y * |q y|) := by
      exact integral_mono hleft_int hright_int fun y => by
        simpa [q, mul_assoc] using
          weighted_laplace_kernel_pointwise_le heta_nonneg heta_one x y (s y)
    _ = 1 / (1 - eta) *
          ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y * |q y| := by
      rw [integral_const_mul]
    _ = 1 / (1 - eta) *
          ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y *
            |Real.exp (eta * y) * s y| := by
      rfl
/-- Weighted `L²` resolvent estimate for a signed bounded source.  This is the
value half of the paper's Lemma 5.3, before applying the power Lipschitz bound. -/
theorem weighted_Psi_value_l2_bound
    {eta : ℝ} (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    {s : ℝ → ℝ} (hs : IsCUnifBdd s)
    (hq_sq : Integrable
      (fun y => (Real.exp (eta * y) * s y) ^ 2)) :
    Integrable
        (fun x => |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) ∧
      (∫ x : ℝ, |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) ≤
        1 / (1 - eta) ^ 2 *
          ∫ y : ℝ, (Real.exp (eta * y) * s y) ^ 2 := by
  have ha : 0 < 1 - eta := sub_pos.mpr heta_one
  let q : ℝ → ℝ := fun y => Real.exp (eta * y) * s y
  let T : ℝ → ℝ := fun x =>
    ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y * |q y|
  have hq_meas : Measurable q := by
    dsimp [q]
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (eta * y)).mul hs.1).measurable
  have hT_contract := laplaceMarkovKernel_l2_contraction ha hq_meas hq_sq
  have hT_sq_int : Integrable (fun x => T x ^ 2) := by
    simpa [T] using hT_contract.1
  have hT_sq_le : (∫ x : ℝ, T x ^ 2) ≤ ∫ y : ℝ, q y ^ 2 := by
    simpa [T] using hT_contract.2
  have hc_nonneg : 0 ≤ 1 / (1 - eta) := by positivity
  have hV_cont : Continuous (fun x => Real.exp (eta * x) * Psi s 1 1 x) :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (eta * x)).mul
      (Psi_continuous one_pos one_pos hs)
  have hdom_int : Integrable
      (fun x => (1 / (1 - eta)) ^ 2 * T x ^ 2) :=
    hT_sq_int.const_mul ((1 / (1 - eta)) ^ 2)
  have hpoint : ∀ x,
      |Real.exp (eta * x) * Psi s 1 1 x| ^ 2 ≤
        (1 / (1 - eta)) ^ 2 * T x ^ 2 := by
    intro x
    have hT_nonneg : 0 ≤ T x := by
      dsimp [T]
      exact integral_nonneg fun y =>
        mul_nonneg (laplaceMarkovKernel_nonneg ha.le x y) (abs_nonneg _)
    have hraw := weighted_Psi_value_pointwise_le
      heta_nonneg heta_one hs hq_sq x
    have hraw' : |Real.exp (eta * x) * Psi s 1 1 x| ≤
        (1 / (1 - eta)) * T x := by
      simpa [q, T] using hraw
    have hsquare := (sq_le_sq₀
      (abs_nonneg (Real.exp (eta * x) * Psi s 1 1 x))
      (mul_nonneg hc_nonneg hT_nonneg)).mpr hraw'
    simpa [mul_pow] using hsquare
  have hV_sq_int : Integrable
      (fun x => |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) := by
    refine Integrable.mono' hdom_int (hV_cont.abs.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨hV_sq_int, ?_⟩
  calc
    (∫ x : ℝ, |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) ≤
        ∫ x : ℝ, (1 / (1 - eta)) ^ 2 * T x ^ 2 :=
      integral_mono hV_sq_int hdom_int hpoint
    _ = (1 / (1 - eta)) ^ 2 * ∫ x : ℝ, T x ^ 2 := by
      rw [integral_const_mul]
    _ ≤ (1 / (1 - eta)) ^ 2 * ∫ y : ℝ, q y ^ 2 :=
      mul_le_mul_of_nonneg_left hT_sq_le (sq_nonneg _)
    _ = 1 / (1 - eta) ^ 2 *
          ∫ y : ℝ, (Real.exp (eta * y) * s y) ^ 2 := by
      dsimp [q]
      field_simp [ne_of_gt ha]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Weighted `L²` control of both a frozen elliptic difference and the
derivative of its exponentially conjugated form.  This is the resolver leaf
used in the nonlinear remainder estimate following (5.31). -/
theorem weighted_frozenElliptic_difference_l2_bound
    (p : CMParams) {M eta : ℝ}
    (hM : 1 ≤ M) (heta_pos : 0 < eta) (heta_one : eta < 1)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable
      (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :
    let U := fun x => Real.exp (eta * x) * (u2 x - u1 x)
    let V := fun x => Real.exp (eta * x) *
      (frozenElliptic p u2 x - frozenElliptic p u1 x)
    (∫ x : ℝ, |V x| ^ 2 ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta) ^ 2 *
          ∫ x : ℝ, |U x| ^ 2) ∧
      (∫ x : ℝ, |deriv V x| ^ 2 ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta ^ 2) *
          ∫ x : ℝ, |U x| ^ 2) := by
  have hraw := Lemma_5_3.holds p.γ M eta p.hγ hM
    heta_pos heta_one u1 u2 hu1 hu2 hu1_mem hu2_mem hclose
  have hpow1 : IsCUnifBdd (fun x => u1 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu1 (fun x => (hu1_mem x).1)
  have hpow2 : IsCUnifBdd (fun x => u2 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu2 (fun x => (hu2_mem x).1)
  have hsignal :
      (fun x => Psi (fun y => u2 y ^ p.γ - u1 y ^ p.γ) 1 1 x) =
        (fun x => frozenElliptic p u2 x - frozenElliptic p u1 x) := by
    funext x
    unfold frozenElliptic
    exact Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow2 x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow1 x))
  have hpoint : ∀ x,
      Psi (fun y => u2 y ^ p.γ - u1 y ^ p.γ) 1 1 x =
        frozenElliptic p u2 x - frozenElliptic p u1 x :=
    fun x => congrFun hsignal x
  dsimp only at hraw ⊢
  simp_rw [hpoint] at hraw
  exact hraw
/-- The same frozen-resolver estimate together with the two square
integrability facts proved internally by Lemma 5.3.  Exporting the
integrability prevents later whole-line energy integrals from using
Mathlib's zero-by-convention value for non-integrable functions. -/
theorem weighted_frozenElliptic_difference_l2_data
    (p : CMParams) {M eta : ℝ}
    (hM : 1 ≤ M) (heta_pos : 0 < eta) (heta_one : eta < 1)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable
      (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :
    let U := fun x => Real.exp (eta * x) * (u2 x - u1 x)
    let V := fun x => Real.exp (eta * x) *
      (frozenElliptic p u2 x - frozenElliptic p u1 x)
    Integrable (fun x => V x ^ 2) ∧
      Integrable (fun x => deriv V x ^ 2) ∧
      (∫ x : ℝ, V x ^ 2) ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta) ^ 2 *
          ∫ x : ℝ, U x ^ 2 ∧
      (∫ x : ℝ, deriv V x ^ 2) ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta ^ 2) *
          ∫ x : ℝ, U x ^ 2 := by
  dsimp only
  let s : ℝ → ℝ := fun x => u2 x ^ p.γ - u1 x ^ p.γ
  have hs : IsCUnifBdd s := by
    dsimp [s]
    exact rpow_difference_isCUnifBdd p.hγ hu1 hu2 hu1_mem hu2_mem
  have hsource := weighted_power_difference_sq_integrable_and_bound
    p.hγ (le_trans zero_le_one hM) hu1 hu2 hu1_mem hu2_mem hclose
  have hvalue := weighted_Psi_value_l2_bound
    heta_pos.le heta_one hs (by simpa [s] using hsource.1)
  have hderiv := weighted_Psi_deriv_l2_bound
    heta_pos heta_one hs (by simpa [s] using hsource.1)
  have hpow1 : IsCUnifBdd (fun x => u1 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu1 (fun x => (hu1_mem x).1)
  have hpow2 : IsCUnifBdd (fun x => u2 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu2 (fun x => (hu2_mem x).1)
  have hsignal :
      (fun x => Psi s 1 1 x) =
        (fun x => frozenElliptic p u2 x - frozenElliptic p u1 x) := by
    funext x
    dsimp [s]
    unfold frozenElliptic
    exact Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow2 x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow1 x))
  have hweighted :
      (fun x => Real.exp (eta * x) * Psi s 1 1 x) =
        (fun x => Real.exp (eta * x) *
          (frozenElliptic p u2 x - frozenElliptic p u1 x)) := by
    funext x
    rw [congrFun hsignal x]
  have hVint : Integrable (fun x =>
      (Real.exp (eta * x) *
        (frozenElliptic p u2 x - frozenElliptic p u1 x)) ^ 2) := by
    refine hvalue.1.congr (Filter.Eventually.of_forall fun x => ?_)
    change |Real.exp (eta * x) * Psi s 1 1 x| ^ 2 =
      (Real.exp (eta * x) *
        (frozenElliptic p u2 x - frozenElliptic p u1 x)) ^ 2
    rw [sq_abs, congrFun hweighted x]
  have hVxint : Integrable (fun x =>
      deriv (fun z => Real.exp (eta * z) *
        (frozenElliptic p u2 z - frozenElliptic p u1 z)) x ^ 2) := by
    rw [← hweighted]
    simpa only [sq_abs] using hderiv.1
  have hbounds := weighted_frozenElliptic_difference_l2_bound p
    hM heta_pos heta_one hu1 hu2 hu1_mem hu2_mem hclose
  exact ⟨hVint, hVxint, by simpa only [sq_abs] using hbounds.1,
    by simpa only [sq_abs] using hbounds.2⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem continuous_reactionFun {a : ℝ} (ha : 0 ≤ a) :
    Continuous (reactionFun a) := by
  unfold reactionFun
  exact continuous_id.mul (continuous_const.sub
    (Real.continuous_rpow_const ha))
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
theorem meanA_mul_sub
    (beta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    meanA beta u U t x * (u t x - U x) =
      (u t x) ^ beta - (U x) ^ beta :=
  meanCoefficient_mul_sub beta (u t x) (U x)
theorem chemFluxDifference_expansion_corrected
    (p : CMParams) (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    (t x : ℝ) (hu : 0 ≤ u t x) (hU : 0 ≤ U x) :
    (p.m * (u t x) ^ (p.m - 1) * deriv (u t) x * deriv (v t) x +
          (u t x) ^ p.m * (v t x - (u t x) ^ p.γ)) -
        (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) =
      fluxB1 p u v t x * (deriv (u t) x - deriv U x) +
        (fluxB2 p u v U t x +
            v t x * meanA p.m u U t x -
              meanA (p.m + p.γ) u U t x) * (u t x - U x) +
        fluxB3 p U x * (deriv (v t) x - deriv V x) +
        fluxB4 p U x * (v t x - V x) := by
  have hm1 := meanA_mul_sub (p.m - 1) u U t x
  have hm := meanA_mul_sub p.m u U t x
  have hmg := meanA_mul_sub (p.m + p.γ) u U t x
  have hupow : (u t x) ^ p.m * (u t x) ^ p.γ =
      (u t x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hu
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  have hUpow : (U x) ^ p.m * (U x) ^ p.γ =
      (U x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hU
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  unfold fluxB1 fluxB2 fluxB3 fluxB4
  linear_combination
    -(p.m * deriv (v t) x * deriv U x) * hm1 -
      v t x * hm + hmg - hupow + hUpow
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Product differentiation plus the elliptic equation realizes the
chemotactic flux derivative.  The `C¹/C²` assumptions are explicit because
the minimal `IsClassicalSolution` structure records only first spatial
differentiability. -/
theorem fluxDerivative_realization
    (p : CMParams) {f g : ℝ → ℝ} {x : ℝ}
    (hf1 : ContDiff ℝ 1 f) (hg2 : ContDiff ℝ 2 g)
    (hell : iteratedDeriv 2 g x - g x + (f x) ^ p.γ = 0) :
    deriv (fun y => (f y) ^ p.m * deriv g y) x =
      p.m * (f x) ^ (p.m - 1) * deriv f x * deriv g x +
        (f x) ^ p.m * (g x - (f x) ^ p.γ) := by
  have hf_diff : Differentiable ℝ f :=
    (contDiff_one_iff_deriv.mp hf1).1
  have hg2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by
    have hsimpa := hg2
    exact hsimpa
  have hgd1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg2').2.2
  have hgd_diff : Differentiable ℝ (deriv g) :=
    (contDiff_one_iff_deriv.mp hgd1).1
  have hpow :
      HasDerivAt (fun y => (f y) ^ p.m)
        (deriv f x * p.m * (f x) ^ (p.m - 1)) x :=
    (hf_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
  have hprod := hpow.mul (hgd_diff x).hasDerivAt
  have hiter : iteratedDeriv 2 g x = deriv (deriv g) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hsecond : deriv (deriv g) x = g x - (f x) ^ p.γ := by
    rw [hiter] at hell
    linarith
  have hfun :
      (fun y => (f y) ^ p.m * deriv g y) =
        (fun y => (f y) ^ p.m) * deriv g := by
    funext y
    rfl
  rw [hfun, hprod.deriv, hsecond]
  ring
/-- The dynamic co-moving flux realization supplied by classical elliptic
regularity at a fixed positive time. -/
theorem coMovingFluxDerivative_realization_of_classical
    (p : CMParams) {T c t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t)) :
    deriv
        (fun y => (coMovingPath c u t y) ^ p.m *
          deriv (coMovingPath c v t) y) x =
      p.m * (coMovingPath c u t x) ^ (p.m - 1) *
          deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
        (coMovingPath c u t x) ^ p.m *
          (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ) := by
  apply fluxDerivative_realization p hu1 hv2
  exact (hsol.shift_space (c * t)).pde_v t x ht0 htT
/-- The traveling-wave flux realization supplied by profile `C¹/C²`
regularity. -/
theorem waveFluxDerivative_realization
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) :=
  fluxDerivative_realization p hU1 hV2 (hTW.ode_V x)
/-- The formal weighted signal derivative is the actual spatial derivative. -/
theorem weightedSignal_space_hasDerivAt
    {η t x : ℝ} {v : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hv : DifferentiableAt ℝ (v t) x) (hV : DifferentiableAt ℝ V x) :
    HasDerivAt (weightedSignal η v V t)
      (weightedSignalX η v V t x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsub := hv.hasDerivAt.sub hV.hasDerivAt
  have hprod := hexp.mul hsub
  change HasDerivAt (fun y => Real.exp (η * y) * (v t y - V y))
    (η * (Real.exp (η * x) * (v t x - V x)) +
      Real.exp (η * x) * (deriv (v t) x - deriv V x)) x
  refine hprod.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- A local power modulus on time differences gives a continuous
Banach-valued trajectory.  The unit-radius guard is exactly the one exported
by `exists_expWeightedL2_holder_of_weightGap`. -/
theorem continuous_of_local_rpow_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {theta C : ℝ} (htheta : 0 < theta)
    {Z : ℝ → E}
    (hholder : ∀ s t, |s - t| ≤ 1 →
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta) :
    Continuous Z := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hmajorTendsto : Tendsto
      (fun s : ℝ => C * |s - t| ^ theta) (nhds t) (nhds 0) := by
    have hcont : Continuous (fun s : ℝ => C * |s - t| ^ theta) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).abs.rpow_const
          (fun _ => Or.inr htheta.le))
    have ht : Tendsto (fun s : ℝ => C * |s - t| ^ theta)
        (nhds t) (nhds (C * |t - t| ^ theta)) := hcont.continuousAt
    simpa only [sub_self, abs_zero, Real.zero_rpow (ne_of_gt htheta),
      mul_zero] using ht
  have hbound : ∀ᶠ s in nhds t,
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta := by
    filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
    apply hholder s t
    have hs' : dist s t < 1 := by
      simpa only [Metric.mem_ball, dist_comm] using hs
    simpa only [Real.dist_eq] using hs'.le
  exact squeeze_zero'
    (Eventually.of_forall fun s => norm_nonneg (Z s - Z t))
    hbound hmajorTendsto
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineRealL2Section_coe_ae
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    (((wholeLineRealL2Section g hg_meas hg2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] g s) := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae
    (g s) (hg_meas s) (hg2 s)
/-- The squared distance between two canonical `L²` sections is the concrete
square integral of the difference of their representatives. -/
theorem wholeLineRealL2Section_norm_sub_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s t : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s -
        wholeLineRealL2Section g hg_meas hg2 t‖ ^ 2 =
      ∫ x : ℝ, (g s x - g t x) ^ 2 := by
  let Zs := wholeLineRealL2Section g hg_meas hg2 s
  let Zt := wholeLineRealL2Section g hg_meas hg2 t
  have hrep :
      (((Zs - Zt : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => g s x - g t x) := by
    filter_upwards [
      Lp.coeFn_sub Zs Zt,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 s,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 t]
      with x hsub hs ht
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hs, ht]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zs - Zt) (Zs - Zt) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zs, Zt, pow_two] using hinner.symm
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise square estimate for a varying bounded coefficient multiplying
a varying scalar field. -/
theorem mul_sub_mul_sq_le_of_abs_le
    {a b u v B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : |a| ≤ B) (hab : |a - b| ≤ D) :
    (a * u - b * v) ^ 2 ≤
      2 * B ^ 2 * (u - v) ^ 2 + 2 * D ^ 2 * v ^ 2 := by
  have hsplit : a * u - b * v = a * (u - v) + (a - b) * v := by ring
  rw [hsplit]
  have hsum : (a * (u - v) + (a - b) * v) ^ 2 ≤
      2 * (a * (u - v)) ^ 2 + 2 * ((a - b) * v) ^ 2 := by
    nlinarith [sq_nonneg (a * (u - v) - (a - b) * v)]
  have ha_sq : a ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hB).2 ha
  have hab_sq : (a - b) ^ 2 ≤ D ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (a - b)) hD).2 hab
  calc
    (a * (u - v) + (a - b) * v) ^ 2 ≤
        2 * (a * (u - v)) ^ 2 + 2 * ((a - b) * v) ^ 2 := hsum
    _ = 2 * a ^ 2 * (u - v) ^ 2 +
        2 * (a - b) ^ 2 * v ^ 2 := by ring
    _ ≤ 2 * B ^ 2 * (u - v) ^ 2 + 2 * D ^ 2 * v ^ 2 := by
      gcongr
/-- Integrable-data form of the bounded-coefficient product estimate. -/
theorem integral_mul_sub_mul_sq_data
    {a b u v : ℝ → ℝ} {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∀ x, |a x| ≤ B) (hab : ∀ x, |a x - b x| ≤ D)
    (hout_meas : AEStronglyMeasurable
      (fun x => a x * u x - b x * v x) volume)
    (huv : Integrable (fun x => (u x - v x) ^ 2) volume)
    (hv : Integrable (fun x => v x ^ 2) volume) :
    Integrable (fun x => (a x * u x - b x * v x) ^ 2) volume ∧
      (∫ x : ℝ, (a x * u x - b x * v x) ^ 2) ≤
        2 * B ^ 2 * (∫ x : ℝ, (u x - v x) ^ 2) +
          2 * D ^ 2 * (∫ x : ℝ, v x ^ 2) := by
  let major : ℝ → ℝ := fun x =>
    2 * B ^ 2 * (u x - v x) ^ 2 + 2 * D ^ 2 * v x ^ 2
  have hmajor : Integrable major volume :=
    (huv.const_mul (2 * B ^ 2)).add (hv.const_mul (2 * D ^ 2))
  have hpoint : ∀ x,
      (a x * u x - b x * v x) ^ 2 ≤ major x := by
    intro x
    exact mul_sub_mul_sq_le_of_abs_le hB hD (ha x) (hab x)
  have hout : Integrable
      (fun x => (a x * u x - b x * v x) ^ 2) volume := by
    refine hmajor.mono' (hout_meas.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, (a x * u x - b x * v x) ^ 2) ≤
        ∫ x : ℝ, major x := integral_mono hout hmajor hpoint
    _ = 2 * B ^ 2 * (∫ x : ℝ, (u x - v x) ^ 2) +
          2 * D ^ 2 * (∫ x : ℝ, v x ^ 2) := by
      dsimp only [major]
      rw [integral_add, integral_const_mul, integral_const_mul]
      · exact huv.const_mul _
      · exact hv.const_mul _
/-- Integrable-data closure for a sum of four strongly `L²` varying scalar
fields. -/
theorem integral_four_sum_sub_sq_data
    {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hout_meas : AEStronglyMeasurable (fun x =>
      (f₁ x + f₂ x + f₃ x + f₄ x) -
        (g₁ x + g₂ x + g₃ x + g₄ x)) volume)
    (h₁ : Integrable (fun x => (f₁ x - g₁ x) ^ 2) volume)
    (h₂ : Integrable (fun x => (f₂ x - g₂ x) ^ 2) volume)
    (h₃ : Integrable (fun x => (f₃ x - g₃ x) ^ 2) volume)
    (h₄ : Integrable (fun x => (f₄ x - g₄ x) ^ 2) volume) :
    Integrable (fun x =>
      ((f₁ x + f₂ x + f₃ x + f₄ x) -
        (g₁ x + g₂ x + g₃ x + g₄ x)) ^ 2) volume ∧
      (∫ x : ℝ,
        ((f₁ x + f₂ x + f₃ x + f₄ x) -
          (g₁ x + g₂ x + g₃ x + g₄ x)) ^ 2) ≤
        4 * ((∫ x : ℝ, (f₁ x - g₁ x) ^ 2) +
          (∫ x : ℝ, (f₂ x - g₂ x) ^ 2) +
          (∫ x : ℝ, (f₃ x - g₃ x) ^ 2) +
          (∫ x : ℝ, (f₄ x - g₄ x) ^ 2)) := by
  let major : ℝ → ℝ := fun x => 4 *
    ((f₁ x - g₁ x) ^ 2 + (f₂ x - g₂ x) ^ 2 +
      (f₃ x - g₃ x) ^ 2 + (f₄ x - g₄ x) ^ 2)
  have hmajor : Integrable major volume :=
    (((h₁.add h₂).add h₃).add h₄).const_mul 4
  have h₁₂ : Integrable (fun x =>
      (f₁ x - g₁ x) ^ 2 + (f₂ x - g₂ x) ^ 2) volume := by
    have hsimpa := h₁.add h₂
    exact hsimpa
  have h₁₂₃ : Integrable (fun x =>
      (f₁ x - g₁ x) ^ 2 + (f₂ x - g₂ x) ^ 2 +
        (f₃ x - g₃ x) ^ 2) volume := by
    have hsimpa := h₁₂.add h₃
    exact hsimpa
  have hpoint : ∀ x,
      ((f₁ x + f₂ x + f₃ x + f₄ x) -
        (g₁ x + g₂ x + g₃ x + g₄ x)) ^ 2 ≤ major x := by
    intro x
    let d₁ := f₁ x - g₁ x
    let d₂ := f₂ x - g₂ x
    let d₃ := f₃ x - g₃ x
    let d₄ := f₄ x - g₄ x
    have hs : (d₁ + d₂ + d₃ + d₄) ^ 2 ≤
        4 * (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + d₄ ^ 2) := by
      nlinarith [sq_nonneg (d₁ - d₂), sq_nonneg (d₁ - d₃),
        sq_nonneg (d₁ - d₄), sq_nonneg (d₂ - d₃),
        sq_nonneg (d₂ - d₄), sq_nonneg (d₃ - d₄)]
    dsimp only [major]
    dsimp only [d₁, d₂, d₃, d₄] at hs
    convert hs using 1
    all_goals ring_nf
  have hout : Integrable (fun x =>
      ((f₁ x + f₂ x + f₃ x + f₄ x) -
        (g₁ x + g₂ x + g₃ x + g₄ x)) ^ 2) volume := by
    refine hmajor.mono' (hout_meas.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ,
        ((f₁ x + f₂ x + f₃ x + f₄ x) -
          (g₁ x + g₂ x + g₃ x + g₄ x)) ^ 2) ≤
        ∫ x : ℝ, major x := integral_mono hout hmajor hpoint
    _ = 4 * ((∫ x : ℝ, (f₁ x - g₁ x) ^ 2) +
          (∫ x : ℝ, (f₂ x - g₂ x) ^ 2) +
          (∫ x : ℝ, (f₃ x - g₃ x) ^ 2) +
          (∫ x : ℝ, (f₄ x - g₄ x) ^ 2)) := by
      dsimp only [major]
      rw [integral_const_mul]
      congr 1
      rw [integral_add h₁₂₃ h₄,
        integral_add h₁₂ h₃,
        integral_add h₁ h₂]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Lemma 5.3 in the exact moving-frame signal fields used by the corrected
energy identity.  The two elliptic equalities are the canonical-resolver
property of the Cauchy solution and of the wave; after those identifications,
no signal estimate remains external. -/
theorem weightedSignal_resolver_bounds
    (p : CMParams) {M η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η < 1)
    (hu : IsCUnifBdd (coMovingPath c u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hVEq : V = frozenElliptic p U)
    (hvDiff : Differentiable ℝ (coMovingPath c v t))
    (hVDiff : Differentiable ℝ V)
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2)) :
    (∫ x : ℝ,
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVxFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  have hraw := weighted_frozenElliptic_difference_l2_bound p hM hη hη1
    hU hu hUM huM hclose
  dsimp only at hraw
  have hZ :
      (fun x => Real.exp (η * x) *
        (frozenElliptic p (coMovingPath c u t) x -
          frozenElliptic p U x)) =
        weightedSignal η (coMovingPath c v) V t := by
    funext x
    simp only [weightedSignal]
    rw [hvEq, hVEq]
  have hZderiv :
      deriv (weightedSignal η (coMovingPath c v) V t) =
        weightedSignalX η (coMovingPath c v) V t := by
    funext x
    exact (weightedSignal_space_hasDerivAt
      (hvDiff x) (hVDiff x)).deriv
  constructor
  · simpa only [weightedPopulation, weightedSignal, hvEq, hVEq,
      weightedResolverVFactor, sq_abs] using hraw.1
  · have hrawx := hraw.2
    rw [hZ, hZderiv] at hrawx
    simpa only [weightedPopulation, weightedResolverVxFactor,
      sq_abs] using hrawx
/-- Lemma 5.3 with the two square-integrability facts needed by the
whole-line remainder integral. -/
theorem weightedSignal_resolver_data
    (p : CMParams) {M η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η < 1)
    (hu : IsCUnifBdd (coMovingPath c u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hVEq : V = frozenElliptic p U)
    (hvDiff : Differentiable ℝ (coMovingPath c v t))
    (hVDiff : Differentiable ℝ V)
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2)) :
    Integrable (fun x =>
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ∧
      Integrable (fun x =>
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ∧
      (∫ x : ℝ,
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVxFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  have hraw := weighted_frozenElliptic_difference_l2_data p hM hη hη1
    hU hu hUM huM hclose
  dsimp only at hraw
  have hZ :
      (fun x => Real.exp (η * x) *
        (frozenElliptic p (coMovingPath c u t) x -
          frozenElliptic p U x)) =
        weightedSignal η (coMovingPath c v) V t := by
    funext x
    simp only [weightedSignal]
    rw [hvEq, hVEq]
  have hZderiv :
      deriv (weightedSignal η (coMovingPath c v) V t) =
        weightedSignalX η (coMovingPath c v) V t := by
    funext x
    exact (weightedSignal_space_hasDerivAt
      (hvDiff x) (hVDiff x)).deriv
  have hVint : Integrable (fun x =>
      (weightedSignal η (coMovingPath c v) V t x) ^ 2) := by
    refine hraw.1.congr (Filter.Eventually.of_forall fun x => ?_)
    change (Real.exp (η * x) *
      (frozenElliptic p (coMovingPath c u t) x -
        frozenElliptic p U x)) ^ 2 =
      (weightedSignal η (coMovingPath c v) V t x) ^ 2
    rw [congrFun hZ x]
  have hVxint : Integrable (fun x =>
      (weightedSignalX η (coMovingPath c v) V t x) ^ 2) := by
    have hx := hraw.2.1
    rw [hZ, hZderiv] at hx
    exact hx
  have hbounds := weightedSignal_resolver_bounds p hM hη hη1
    hu hU huM hUM hvEq hVEq hvDiff hVDiff hclose
  exact ⟨hVint, hVxint, hbounds.1, hbounds.2⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact exponential conjugation of the corrected flux-derivative identity.
The two derivative realizations are supplied by the classical PDE and the
traveling-wave elliptic equation. -/
theorem weightedFluxDerivativeExpanded_eq
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x) (hU : 0 ≤ U x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    Real.exp (eta * x) *
        (deriv
            (fun y => (coMovingPath c u t y) ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x) =
      weightedFluxDerivativeExpanded p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x := by
  rw [coMovingFluxDerivative_realization_of_classical
      p hsol ht0 htT hu1 hv2,
    waveFluxDerivative_realization p hTW hU1 hV2,
    chemFluxDifference_expansion_corrected p
      (coMovingPath c u) (coMovingPath c v) U V t x hu hU]
  unfold weightedFluxDerivativeExpanded
  unfold weightedPopulationX weightedPopulation
  unfold weightedSignalX weightedSignal
  unfold correctedChemZeroCoefficient
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Measurability of the expanded flux trajectory follows termwise from
the four coefficient and four field representatives. -/
theorem weightedFluxDerivativeExpandedTrajectory_aestronglyMeasurable
    (p : CMParams) (eta : ℝ)
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {W Wx Z Zx : ℝ → ℝ → ℝ} (t : ℝ)
    (hB1 : AEStronglyMeasurable (fluxB1 p u v t) volume)
    (hB2 : AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta u v U t) volume)
    (hB3 : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB4 : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hW : AEStronglyMeasurable (W t) volume)
    (hWx : AEStronglyMeasurable (Wx t) volume)
    (hZ : AEStronglyMeasurable (Z t) volume)
    (hZx : AEStronglyMeasurable (Zx t) volume) :
    AEStronglyMeasurable
      (weightedFluxDerivativeExpandedTrajectory
        p eta u v U W Wx Z Zx t) volume := by
  have hsimpa := (((hB1.mul hWx).add (hB2.mul hW)).add (hB3.mul hZx)).add
      (hB4.mul hZ)
  exact hsimpa
/-- Measurability of the expanded reaction trajectory follows from its
coefficient and weighted population representatives. -/
theorem weightedReactionExpandedTrajectory_aestronglyMeasurable
    (p : CMParams) {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {W : ℝ → ℝ → ℝ} (t : ℝ)
    (hcoef : AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) u U t x) volume)
    (hW : AEStronglyMeasurable (W t) volume) :
    AEStronglyMeasurable
      (weightedReactionExpandedTrajectory p u U W t) volume := by
  have hsimpa := hcoef.mul hW
  exact hsimpa
/-- Algebraic identification of the expanded generator forcing with the
already named lower-order source after removal of the zero-order term of
the conjugated heat generator. -/
theorem weightedGeneratorForcingExpandedTrajectory_eq
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ → ℝ) (t x : ℝ) :
    weightedGeneratorForcingExpandedTrajectory
        p eta u v U W Wx Z Zx t x =
      weightedLowerOrderSource p eta c u v U
          (W t) (Wx t) (Z t) (Zx t) t x -
        (eta ^ 2 - c * eta) * W t x := by
  unfold weightedGeneratorForcingExpandedTrajectory
    weightedFluxDerivativeExpandedTrajectory
    weightedReactionExpandedTrajectory
    weightedFluxDerivativeExpanded
    weightedLowerOrderSource
    correctedJ2Coefficient
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The four-term lower-order source, after removal of the zero-order growth
already contained in `weightedMovingHeatEta`, is exactly the physical
chemotaxis-plus-reaction forcing. -/
theorem weightedLowerOrderSource_sub_growth_eq_generatorForcing
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x) (hU : 0 ≤ U x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedLowerOrderSource p eta c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x -
      (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x =
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x := by
  have hflux := weightedFluxDerivativeExpanded_eq
    p (eta := eta) (t := t) (x := x)
    hsol ht0 htT hTW hu hU hu1 hv2 hU1 hV2
  have hpow_u : coMovingPath c u t x *
      (coMovingPath c u t x) ^ p.α =
      (coMovingPath c u t x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hu zero_le_one
      (zero_le_one.trans p.hα), Real.rpow_one]
  have hpow_U : U x * (U x) ^ p.α = (U x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hU zero_le_one
      (zero_le_one.trans p.hα), Real.rpow_one]
  have hreact :
      reactionFun p.α (coMovingPath c u t x) -
          reactionFun p.α (U x) =
        (1 - meanA (1 + p.α) (coMovingPath c u) U t x) *
          (coMovingPath c u t x - U x) := by
    have hA := meanA_mul_sub
      (1 + p.α) (coMovingPath c u) U t x
    unfold reactionFun
    rw [show coMovingPath c u t x *
          (1 - coMovingPath c u t x ^ p.α) =
        coMovingPath c u t x -
          coMovingPath c u t x * coMovingPath c u t x ^ p.α by ring,
      show U x * (1 - U x ^ p.α) =
        U x - U x * U x ^ p.α by ring,
      hpow_u, hpow_U]
    ring_nf at hA ⊢
    linarith
  unfold weightedLowerOrderSource correctedJ2Coefficient
    weightedGeneratorForcing weightedPopulation
  rw [show Real.exp (eta * x) *
        (-p.χ *
            (deriv
                (fun y => coMovingPath c u t y ^ p.m *
                  deriv (coMovingPath c v t) y) x -
              deriv (fun y => U y ^ p.m * deriv V y) x) +
          (reactionFun p.α (coMovingPath c u t x) -
            reactionFun p.α (U x))) =
      -p.χ * (Real.exp (eta * x) *
        (deriv
            (fun y => coMovingPath c u t y ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => U y ^ p.m * deriv V y) x)) +
        Real.exp (eta * x) *
          (reactionFun p.α (coMovingPath c u t x) -
            reactionFun p.α (U x)) by ring,
      hflux]
  unfold weightedFluxDerivativeExpanded
    weightedPopulationX weightedPopulation
    weightedSignalX weightedSignal
  rw [hreact]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- On a classical positive-time slice, the expanded exact-weight forcing
with the actual weighted population and signal fields agrees pointwise with
the physical generator forcing. -/
theorem weightedGeneratorForcingExpandedTrajectory_eq_generatorForcing
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedGeneratorForcingExpandedTrajectory p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U)
        (weightedPopulationX eta (coMovingPath c u) U)
        (weightedSignal eta (coMovingPath c v) V)
        (weightedSignalX eta (coMovingPath c v) V) t x =
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t x := by
  calc
    weightedGeneratorForcingExpandedTrajectory p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U)
        (weightedPopulationX eta (coMovingPath c u) U)
        (weightedSignal eta (coMovingPath c v) V)
        (weightedSignalX eta (coMovingPath c v) V) t x =
      weightedLowerOrderSource p eta c
          (coMovingPath c u) (coMovingPath c v) U
          (weightedPopulation eta (coMovingPath c u) U t)
          (weightedPopulationX eta (coMovingPath c u) U t)
          (weightedSignal eta (coMovingPath c v) V t)
          (weightedSignalX eta (coMovingPath c v) V t) t x -
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x :=
      weightedGeneratorForcingExpandedTrajectory_eq
        p eta c (coMovingPath c u) (coMovingPath c v) U
          (weightedPopulation eta (coMovingPath c u) U)
          (weightedPopulationX eta (coMovingPath c u) U)
          (weightedSignal eta (coMovingPath c v) V)
          (weightedSignalX eta (coMovingPath c v) V) t x
    _ = weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t x :=
      weightedLowerOrderSource_sub_growth_eq_generatorForcing
        p hsol ht0 htT hTW hu (hTW.U_pos x).le
          hu1 hv2 hU1 hV2
/-- Function-valued form of the classical pointwise identification. -/
theorem weightedGeneratorForcingExpandedTrajectory_fun_eq_generatorForcing
    (p : CMParams) {T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : ∀ x, 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedGeneratorForcingExpandedTrajectory p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U)
        (weightedPopulationX eta (coMovingPath c u) U)
        (weightedSignal eta (coMovingPath c v) V)
        (weightedSignalX eta (coMovingPath c v) V) t =
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t := by
  funext x
  exact weightedGeneratorForcingExpandedTrajectory_eq_generatorForcing
    p hsol ht0 htT hTW (hu x) hu1 hv2 hU1 hV2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The genuine exponentially weighted flux derivative is strongly
measurable whenever the population and signal slices are classically `C²`.
The proof uses the physical product-rule representatives supplied by the PDE
and the traveling-wave equation. -/
theorem weightedFluxDerivative_aestronglyMeasurable_of_classical_slices
    (p : CMParams) {T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) :
    AEStronglyMeasurable (fun x : ℝ =>
      Real.exp (eta * x) *
        (deriv
            (fun y => (coMovingPath c u t y) ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x)) volume := by
  let actual : ℝ → ℝ := fun x =>
    Real.exp (eta * x) *
      (deriv
          (fun y => (coMovingPath c u t y) ^ p.m *
            deriv (coMovingPath c v t) y) x -
        deriv (fun y => (U y) ^ p.m * deriv V y) x)
  let physical : ℝ → ℝ := fun x => Real.exp (eta * x) *
    ((p.m * (coMovingPath c u t x) ^ (p.m - 1) *
          deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
        (coMovingPath c u t x) ^ p.m *
          (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) -
      (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ)))
  have hphysical_cont : Continuous physical := by
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hu : Continuous (coMovingPath c u t) := hu2.continuous
    have hv : Continuous (coMovingPath c v t) := hv2.continuous
    have hU : Continuous U := hU2.continuous
    have hV : Continuous V := hV2.continuous
    have hux : Continuous (deriv (coMovingPath c u t)) :=
      hu2.continuous_deriv (by norm_num)
    have hvx : Continuous (deriv (coMovingPath c v t)) :=
      hv2.continuous_deriv (by norm_num)
    have hUx : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
    have hVx : Continuous (deriv V) := hV2.continuous_deriv (by norm_num)
    have hm0 : 0 ≤ p.m := zero_le_one.trans p.hm
    have hm10 : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
    have hgamma0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
    have hupowm : Continuous (fun x => (coMovingPath c u t x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hu
    have hupowm1 : Continuous
        (fun x => (coMovingPath c u t x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hu
    have hupowgamma : Continuous
        (fun x => (coMovingPath c u t x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0).comp hu
    have hUpowm : Continuous (fun x => (U x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hU
    have hUpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hU
    have hUpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0).comp hU
    have hdynamic : Continuous (fun x =>
        p.m * (coMovingPath c u t x) ^ (p.m - 1) *
            deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
          (coMovingPath c u t x) ^ p.m *
            (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) :=
      (((continuous_const.mul hupowm1).mul hux).mul hvx).add
        (hupowm.mul (hv.sub hupowgamma))
    have hwave : Continuous (fun x =>
        p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (((continuous_const.mul hUpowm1).mul hUx).mul hVx).add
        (hUpowm.mul (hV.sub hUpowgamma))
    dsimp only [physical]
    exact hexp.mul (hdynamic.sub hwave)
  have hactual_physical : ∀ x, actual x = physical x := by
    intro x
    dsimp only [actual, physical]
    rw [coMovingFluxDerivative_realization_of_classical
        p hsol ht0 htT (hu2.of_le (by norm_num)) hv2,
      waveFluxDerivative_realization p hTW
        (hU2.of_le (by norm_num)) hV2]
  exact hphysical_cont.aestronglyMeasurable.congr
    (Eventually.of_forall fun x => (hactual_physical x).symm)
/-- Classical slice regularity automatically supplies the measurability of
the full weighted generator forcing. -/
theorem weightedGeneratorForcing_aestronglyMeasurable_of_classical_slices
    (p : CMParams) {T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) :
    AEStronglyMeasurable
      (weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t) volume := by
  have hflux :=
    weightedFluxDerivative_aestronglyMeasurable_of_classical_slices
      p (eta := eta) hsol ht0 htT hTW hu2 hv2 hU2 hV2
  have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hru : Continuous (fun x => reactionFun p.α
      (coMovingPath c u t x)) :=
    (continuous_reactionFun (zero_le_one.trans p.hα)).comp hu2.continuous
  have hrU : Continuous (fun x => reactionFun p.α (U x)) :=
    (continuous_reactionFun (zero_le_one.trans p.hα)).comp hU2.continuous
  have hreact : AEStronglyMeasurable (fun x : ℝ =>
      Real.exp (eta * x) *
        (reactionFun p.α (coMovingPath c u t x) -
          reactionFun p.α (U x))) volume :=
    (hexp.mul (hru.sub hrU)).aestronglyMeasurable
  refine ((hflux.const_mul (-p.χ)).add hreact).congr
    (Eventually.of_forall fun x => ?_)
  change
    -p.χ * (Real.exp (eta * x) *
        (deriv
            (fun y => (coMovingPath c u t y) ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x)) +
        Real.exp (eta * x) *
          (reactionFun p.α (coMovingPath c u t x) -
            reactionFun p.α (U x)) =
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t x
  unfold weightedGeneratorForcing
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Quantitative bounded-coefficient product estimate with a common scalar
modulus.  The field difference and the coefficient difference are measured
at the same nonnegative scale `rho`. -/
theorem integral_mul_sub_mul_sq_data_of_modulus
    {a b u v : ℝ → ℝ}
    {B D E H rho : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hrho : 0 ≤ rho)
    (ha : ∀ x, |a x| ≤ B)
    (hab : ∀ x, |a x - b x| ≤ D * rho)
    (hout_meas : AEStronglyMeasurable
      (fun x => a x * u x - b x * v x) volume)
    (huv : Integrable (fun x => (u x - v x) ^ 2) volume)
    (hv : Integrable (fun x => v x ^ 2) volume)
    (huv_bound : (∫ x : ℝ, (u x - v x) ^ 2) ≤ H ^ 2 * rho ^ 2)
    (hv_bound : (∫ x : ℝ, v x ^ 2) ≤ E ^ 2) :
    Integrable (fun x => (a x * u x - b x * v x) ^ 2) volume ∧
      (∫ x : ℝ, (a x * u x - b x * v x) ^ 2) ≤
        2 * (B ^ 2 * H ^ 2 + D ^ 2 * E ^ 2) * rho ^ 2 := by
  have _ := hE
  have _ := hH
  have hDrho : 0 ≤ D * rho := mul_nonneg hD hrho
  have hraw := integral_mul_sub_mul_sq_data hB hDrho ha hab
    hout_meas huv hv
  refine ⟨hraw.1, hraw.2.trans ?_⟩
  have hBsq : 0 ≤ 2 * B ^ 2 := mul_nonneg (by norm_num) (sq_nonneg B)
  have hDsq : 0 ≤ 2 * (D * rho) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg (D * rho))
  calc
    2 * B ^ 2 * (∫ x : ℝ, (u x - v x) ^ 2) +
        2 * (D * rho) ^ 2 * (∫ x : ℝ, v x ^ 2) ≤
      2 * B ^ 2 * (H ^ 2 * rho ^ 2) +
        2 * (D * rho) ^ 2 * E ^ 2 := by
          gcongr
    _ = 2 * (B ^ 2 * H ^ 2 + D ^ 2 * E ^ 2) * rho ^ 2 := by
      ring
/-- Four quantitative product estimates at one common modulus may be
assembled without a pointwise spatial dominator. -/
theorem integral_four_product_sum_sub_sq_data_of_modulus
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ → ℝ}
    {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℝ → ℝ}
    {B₁ B₂ B₃ B₄ D₁ D₂ D₃ D₄ : ℝ}
    {E₁ E₂ E₃ E₄ H₁ H₂ H₃ H₄ rho : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hB₃ : 0 ≤ B₃) (hB₄ : 0 ≤ B₄)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hD₃ : 0 ≤ D₃) (hD₄ : 0 ≤ D₄)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hE₃ : 0 ≤ E₃) (hE₄ : 0 ≤ E₄)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hH₃ : 0 ≤ H₃) (hH₄ : 0 ≤ H₄)
    (hrho : 0 ≤ rho)
    (ha₁ : ∀ x, |a₁ x| ≤ B₁) (ha₂ : ∀ x, |a₂ x| ≤ B₂)
    (ha₃ : ∀ x, |a₃ x| ≤ B₃) (ha₄ : ∀ x, |a₄ x| ≤ B₄)
    (hab₁ : ∀ x, |a₁ x - b₁ x| ≤ D₁ * rho)
    (hab₂ : ∀ x, |a₂ x - b₂ x| ≤ D₂ * rho)
    (hab₃ : ∀ x, |a₃ x - b₃ x| ≤ D₃ * rho)
    (hab₄ : ∀ x, |a₄ x - b₄ x| ≤ D₄ * rho)
    (hout_meas : AEStronglyMeasurable (fun x =>
      (a₁ x * u₁ x + a₂ x * u₂ x + a₃ x * u₃ x + a₄ x * u₄ x) -
        (b₁ x * v₁ x + b₂ x * v₂ x + b₃ x * v₃ x + b₄ x * v₄ x)) volume)
    (h₁meas : AEStronglyMeasurable (fun x => a₁ x * u₁ x - b₁ x * v₁ x) volume)
    (h₂meas : AEStronglyMeasurable (fun x => a₂ x * u₂ x - b₂ x * v₂ x) volume)
    (h₃meas : AEStronglyMeasurable (fun x => a₃ x * u₃ x - b₃ x * v₃ x) volume)
    (h₄meas : AEStronglyMeasurable (fun x => a₄ x * u₄ x - b₄ x * v₄ x) volume)
    (h₁diff : Integrable (fun x => (u₁ x - v₁ x) ^ 2) volume)
    (h₂diff : Integrable (fun x => (u₂ x - v₂ x) ^ 2) volume)
    (h₃diff : Integrable (fun x => (u₃ x - v₃ x) ^ 2) volume)
    (h₄diff : Integrable (fun x => (u₄ x - v₄ x) ^ 2) volume)
    (hv₁ : Integrable (fun x => v₁ x ^ 2) volume)
    (hv₂ : Integrable (fun x => v₂ x ^ 2) volume)
    (hv₃ : Integrable (fun x => v₃ x ^ 2) volume)
    (hv₄ : Integrable (fun x => v₄ x ^ 2) volume)
    (h₁diff_bound : (∫ x : ℝ, (u₁ x - v₁ x) ^ 2) ≤ H₁ ^ 2 * rho ^ 2)
    (h₂diff_bound : (∫ x : ℝ, (u₂ x - v₂ x) ^ 2) ≤ H₂ ^ 2 * rho ^ 2)
    (h₃diff_bound : (∫ x : ℝ, (u₃ x - v₃ x) ^ 2) ≤ H₃ ^ 2 * rho ^ 2)
    (h₄diff_bound : (∫ x : ℝ, (u₄ x - v₄ x) ^ 2) ≤ H₄ ^ 2 * rho ^ 2)
    (hv₁_bound : (∫ x : ℝ, v₁ x ^ 2) ≤ E₁ ^ 2)
    (hv₂_bound : (∫ x : ℝ, v₂ x ^ 2) ≤ E₂ ^ 2)
    (hv₃_bound : (∫ x : ℝ, v₃ x ^ 2) ≤ E₃ ^ 2)
    (hv₄_bound : (∫ x : ℝ, v₄ x ^ 2) ≤ E₄ ^ 2) :
    Integrable (fun x =>
      ((a₁ x * u₁ x + a₂ x * u₂ x + a₃ x * u₃ x + a₄ x * u₄ x) -
        (b₁ x * v₁ x + b₂ x * v₂ x + b₃ x * v₃ x + b₄ x * v₄ x)) ^ 2) volume ∧
      (∫ x : ℝ,
        ((a₁ x * u₁ x + a₂ x * u₂ x + a₃ x * u₃ x + a₄ x * u₄ x) -
          (b₁ x * v₁ x + b₂ x * v₂ x + b₃ x * v₃ x + b₄ x * v₄ x)) ^ 2) ≤
        8 * ((B₁ ^ 2 * H₁ ^ 2 + D₁ ^ 2 * E₁ ^ 2) +
          (B₂ ^ 2 * H₂ ^ 2 + D₂ ^ 2 * E₂ ^ 2) +
          (B₃ ^ 2 * H₃ ^ 2 + D₃ ^ 2 * E₃ ^ 2) +
          (B₄ ^ 2 * H₄ ^ 2 + D₄ ^ 2 * E₄ ^ 2)) * rho ^ 2 := by
  have h₁ := integral_mul_sub_mul_sq_data_of_modulus
    hB₁ hD₁ hE₁ hH₁ hrho ha₁ hab₁ h₁meas h₁diff hv₁
      h₁diff_bound hv₁_bound
  have h₂ := integral_mul_sub_mul_sq_data_of_modulus
    hB₂ hD₂ hE₂ hH₂ hrho ha₂ hab₂ h₂meas h₂diff hv₂
      h₂diff_bound hv₂_bound
  have h₃ := integral_mul_sub_mul_sq_data_of_modulus
    hB₃ hD₃ hE₃ hH₃ hrho ha₃ hab₃ h₃meas h₃diff hv₃
      h₃diff_bound hv₃_bound
  have h₄ := integral_mul_sub_mul_sq_data_of_modulus
    hB₄ hD₄ hE₄ hH₄ hrho ha₄ hab₄ h₄meas h₄diff hv₄
      h₄diff_bound hv₄_bound
  have hsum := integral_four_sum_sub_sq_data hout_meas h₁.1 h₂.1 h₃.1 h₄.1
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  calc
    4 * ((∫ x : ℝ, (a₁ x * u₁ x - b₁ x * v₁ x) ^ 2) +
          (∫ x : ℝ, (a₂ x * u₂ x - b₂ x * v₂ x) ^ 2) +
          (∫ x : ℝ, (a₃ x * u₃ x - b₃ x * v₃ x) ^ 2) +
          (∫ x : ℝ, (a₄ x * u₄ x - b₄ x * v₄ x) ^ 2)) ≤
        4 * (2 * (B₁ ^ 2 * H₁ ^ 2 + D₁ ^ 2 * E₁ ^ 2) * rho ^ 2 +
          2 * (B₂ ^ 2 * H₂ ^ 2 + D₂ ^ 2 * E₂ ^ 2) * rho ^ 2 +
          2 * (B₃ ^ 2 * H₃ ^ 2 + D₃ ^ 2 * E₃ ^ 2) * rho ^ 2 +
          2 * (B₄ ^ 2 * H₄ ^ 2 + D₄ ^ 2 * E₄ ^ 2) * rho ^ 2) := by
            nlinarith [h₁.2, h₂.2, h₃.2, h₄.2]
    _ = 8 * ((B₁ ^ 2 * H₁ ^ 2 + D₁ ^ 2 * E₁ ^ 2) +
          (B₂ ^ 2 * H₂ ^ 2 + D₂ ^ 2 * E₂ ^ 2) +
          (B₃ ^ 2 * H₃ ^ 2 + D₃ ^ 2 * E₃ ^ 2) +
          (B₄ ^ 2 * H₄ ^ 2 + D₄ ^ 2 * E₄ ^ 2)) * rho ^ 2 := by
      ring
/-- Quantitative exact-weight estimate for the four-product expanded
chemotactic flux derivative. -/
theorem weightedFluxDerivativeExpandedTrajectory_sub_sq_data_of_modulus
    (p : CMParams) (eta : ℝ)
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {W Wx Z Zx : ℝ → ℝ → ℝ} {s t : ℝ}
    {K₁ K₂ K₃ K₄ D₁ D₂ : ℝ}
    {EW EWx EZ EZx HW HWx HZ HZx rho : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hEZ : 0 ≤ EZ) (hEZx : 0 ≤ EZx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hHZ : 0 ≤ HZ) (hHZx : 0 ≤ HZx)
    (hrho : 0 ≤ rho)
    (hB₁_bound : ∀ x, |fluxB1 p u v s x| ≤ K₁)
    (hB₁_diff : ∀ x,
      |fluxB1 p u v s x - fluxB1 p u v t x| ≤ D₁ * rho)
    (hB₂_bound : ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U s x| ≤ K₂)
    (hB₂_diff : ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U s x -
        weightedFluxPopulationCoefficient p eta u v U t x| ≤
          D₂ * rho)
    (hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃)
    (hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄)
    (hB₁_meas : ∀ q,
      AEStronglyMeasurable (fluxB1 p u v q) volume)
    (hB₂_meas : ∀ q, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta u v U q) volume)
    (hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hW_meas : ∀ q, AEStronglyMeasurable (W q) volume)
    (hWx_meas : ∀ q, AEStronglyMeasurable (Wx q) volume)
    (hZ_meas : ∀ q, AEStronglyMeasurable (Z q) volume)
    (hZx_meas : ∀ q, AEStronglyMeasurable (Zx q) volume)
    (hW_diff : Integrable (fun x => (W s x - W t x) ^ 2) volume)
    (hWx_diff : Integrable (fun x => (Wx s x - Wx t x) ^ 2) volume)
    (hZ_diff : Integrable (fun x => (Z s x - Z t x) ^ 2) volume)
    (hZx_diff : Integrable (fun x => (Zx s x - Zx t x) ^ 2) volume)
    (hW_t : Integrable (fun x => W t x ^ 2) volume)
    (hWx_t : Integrable (fun x => Wx t x ^ 2) volume)
    (hZ_t : Integrable (fun x => Z t x ^ 2) volume)
    (hZx_t : Integrable (fun x => Zx t x ^ 2) volume)
    (hW_diff_bound : (∫ x : ℝ, (W s x - W t x) ^ 2) ≤ HW ^ 2 * rho ^ 2)
    (hWx_diff_bound : (∫ x : ℝ, (Wx s x - Wx t x) ^ 2) ≤ HWx ^ 2 * rho ^ 2)
    (hZ_diff_bound : (∫ x : ℝ, (Z s x - Z t x) ^ 2) ≤ HZ ^ 2 * rho ^ 2)
    (hZx_diff_bound : (∫ x : ℝ, (Zx s x - Zx t x) ^ 2) ≤ HZx ^ 2 * rho ^ 2)
    (hW_t_bound : (∫ x : ℝ, W t x ^ 2) ≤ EW ^ 2)
    (hWx_t_bound : (∫ x : ℝ, Wx t x ^ 2) ≤ EWx ^ 2)
    (hZ_t_bound : (∫ x : ℝ, Z t x ^ 2) ≤ EZ ^ 2)
    (hZx_t_bound : (∫ x : ℝ, Zx t x ^ 2) ≤ EZx ^ 2) :
    Integrable (fun x =>
      (weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx s x -
        weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx t x) ^ 2) volume ∧
      (∫ x : ℝ,
        (weightedFluxDerivativeExpandedTrajectory
            p eta u v U W Wx Z Zx s x -
          weightedFluxDerivativeExpandedTrajectory
            p eta u v U W Wx Z Zx t x) ^ 2) ≤
        8 * ((K₁ ^ 2 * HWx ^ 2 + D₁ ^ 2 * EWx ^ 2) +
          (K₂ ^ 2 * HW ^ 2 + D₂ ^ 2 * EW ^ 2) +
          K₃ ^ 2 * HZx ^ 2 + K₄ ^ 2 * HZ ^ 2) * rho ^ 2 := by
  let a₁ : ℝ → ℝ := fluxB1 p u v s
  let b₁ : ℝ → ℝ := fluxB1 p u v t
  let a₂ : ℝ → ℝ := weightedFluxPopulationCoefficient p eta u v U s
  let b₂ : ℝ → ℝ := weightedFluxPopulationCoefficient p eta u v U t
  let a₃ : ℝ → ℝ := fluxB3 p U
  let a₄ : ℝ → ℝ := weightedFluxSignalCoefficient p eta U
  have h₁meas : AEStronglyMeasurable
      (fun x => a₁ x * Wx s x - b₁ x * Wx t x) volume :=
    ((hB₁_meas s).mul (hWx_meas s)).sub ((hB₁_meas t).mul (hWx_meas t))
  have h₂meas : AEStronglyMeasurable
      (fun x => a₂ x * W s x - b₂ x * W t x) volume :=
    ((hB₂_meas s).mul (hW_meas s)).sub ((hB₂_meas t).mul (hW_meas t))
  have h₃meas : AEStronglyMeasurable
      (fun x => a₃ x * Zx s x - a₃ x * Zx t x) volume :=
    (hB₃_meas.mul (hZx_meas s)).sub (hB₃_meas.mul (hZx_meas t))
  have h₄meas : AEStronglyMeasurable
      (fun x => a₄ x * Z s x - a₄ x * Z t x) volume :=
    (hB₄_meas.mul (hZ_meas s)).sub (hB₄_meas.mul (hZ_meas t))
  have hsum_s : AEStronglyMeasurable (fun x =>
      a₁ x * Wx s x + a₂ x * W s x + a₃ x * Zx s x + a₄ x * Z s x)
      volume :=
    ((((hB₁_meas s).mul (hWx_meas s)).add
      ((hB₂_meas s).mul (hW_meas s))).add
      (hB₃_meas.mul (hZx_meas s))).add
      (hB₄_meas.mul (hZ_meas s))
  have hsum_t : AEStronglyMeasurable (fun x =>
      b₁ x * Wx t x + b₂ x * W t x + a₃ x * Zx t x + a₄ x * Z t x)
      volume :=
    ((((hB₁_meas t).mul (hWx_meas t)).add
      ((hB₂_meas t).mul (hW_meas t))).add
      (hB₃_meas.mul (hZx_meas t))).add
      (hB₄_meas.mul (hZ_meas t))
  have hout_meas : AEStronglyMeasurable (fun x =>
      (a₁ x * Wx s x + a₂ x * W s x + a₃ x * Zx s x + a₄ x * Z s x) -
        (b₁ x * Wx t x + b₂ x * W t x + a₃ x * Zx t x + a₄ x * Z t x)) volume :=
    hsum_s.sub hsum_t
  have hraw := integral_four_product_sum_sub_sq_data_of_modulus
    hK₁ hK₂ hK₃ hK₄ hD₁ hD₂ (show 0 ≤ (0 : ℝ) by norm_num)
      (show 0 ≤ (0 : ℝ) by norm_num)
      hEWx hEW hEZx hEZ hHWx hHW hHZx hHZ hrho
      hB₁_bound hB₂_bound hB₃_bound hB₄_bound
      hB₁_diff hB₂_diff (fun x => by simp [a₃]) (fun x => by simp [a₄])
      hout_meas h₁meas h₂meas h₃meas h₄meas
      hWx_diff hW_diff hZx_diff hZ_diff hWx_t hW_t hZx_t hZ_t
      hWx_diff_bound hW_diff_bound hZx_diff_bound hZ_diff_bound
      hWx_t_bound hW_t_bound hZx_t_bound hZ_t_bound
  simpa [weightedFluxDerivativeExpandedTrajectory,
    weightedFluxDerivativeExpanded,
    weightedFluxPopulationCoefficient,
    weightedFluxSignalCoefficient, a₁, b₁, a₂, b₂, a₃, a₄] using hraw
/-- Quantitative exact-weight estimate for the reaction mean-coefficient
product. -/
theorem weightedReactionExpandedTrajectory_sub_sq_data_of_modulus
    (p : CMParams)
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {W : ℝ → ℝ → ℝ} {s t : ℝ}
    {K D EW HW rho : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hEW : 0 ≤ EW) (hHW : 0 ≤ HW)
    (hrho : 0 ≤ rho)
    (hcoef_bound : ∀ x,
      |1 - meanA (1 + p.α) u U s x| ≤ K)
    (hcoef_diff : ∀ x,
      |(1 - meanA (1 + p.α) u U s x) -
        (1 - meanA (1 + p.α) u U t x)| ≤ D * rho)
    (hcoef_meas : ∀ q, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) u U q x) volume)
    (hW_meas : ∀ q, AEStronglyMeasurable (W q) volume)
    (hW_diff : Integrable (fun x => (W s x - W t x) ^ 2) volume)
    (hW_t : Integrable (fun x => W t x ^ 2) volume)
    (hW_diff_bound : (∫ x : ℝ, (W s x - W t x) ^ 2) ≤ HW ^ 2 * rho ^ 2)
    (hW_t_bound : (∫ x : ℝ, W t x ^ 2) ≤ EW ^ 2) :
    Integrable (fun x =>
      (weightedReactionExpandedTrajectory p u U W s x -
        weightedReactionExpandedTrajectory p u U W t x) ^ 2) volume ∧
      (∫ x : ℝ,
        (weightedReactionExpandedTrajectory p u U W s x -
          weightedReactionExpandedTrajectory p u U W t x) ^ 2) ≤
        2 * (K ^ 2 * HW ^ 2 + D ^ 2 * EW ^ 2) * rho ^ 2 := by
  let as : ℝ → ℝ := fun x => 1 - meanA (1 + p.α) u U s x
  let bt : ℝ → ℝ := fun x => 1 - meanA (1 + p.α) u U t x
  have hout_meas : AEStronglyMeasurable
      (fun x => as x * W s x - bt x * W t x) volume :=
    ((hcoef_meas s).mul (hW_meas s)).sub ((hcoef_meas t).mul (hW_meas t))
  simpa [weightedReactionExpandedTrajectory, as, bt] using
    (integral_mul_sub_mul_sq_data_of_modulus
      hK hD hEW hHW hrho hcoef_bound hcoef_diff hout_meas
        hW_diff hW_t hW_diff_bound hW_t_bound)
/-- A fixed scalar multiple of one varying field plus a second varying field
retains an explicit common square modulus.  `CF` and `CR` are squared
modulus constants, so no square-root algebra is needed in scalar forcing
assemblies. -/
theorem integral_const_mul_add_sub_sq_data_of_modulus
    {Fₛ Fₜ Rₛ Rₜ : ℝ → ℝ} {q CF CR rho : ℝ}
    (hCF : 0 ≤ CF) (hCR : 0 ≤ CR) (hrho : 0 ≤ rho)
    (hout_meas : AEStronglyMeasurable (fun x =>
      (q * Fₛ x + Rₛ x) - (q * Fₜ x + Rₜ x)) volume)
    (hF : Integrable (fun x => (Fₛ x - Fₜ x) ^ 2) volume)
    (hR : Integrable (fun x => (Rₛ x - Rₜ x) ^ 2) volume)
    (hF_bound : (∫ x : ℝ, (Fₛ x - Fₜ x) ^ 2) ≤ CF * rho ^ 2)
    (hR_bound : (∫ x : ℝ, (Rₛ x - Rₜ x) ^ 2) ≤ CR * rho ^ 2) :
    Integrable (fun x =>
      ((q * Fₛ x + Rₛ x) - (q * Fₜ x + Rₜ x)) ^ 2) volume ∧
      (∫ x : ℝ,
        ((q * Fₛ x + Rₛ x) - (q * Fₜ x + Rₜ x)) ^ 2) ≤
        2 * (q ^ 2 * CF + CR) * rho ^ 2 := by
  have _ := hCF
  have _ := hCR
  have _ := hrho
  let major : ℝ → ℝ := fun x =>
    2 * q ^ 2 * (Fₛ x - Fₜ x) ^ 2 + 2 * (Rₛ x - Rₜ x) ^ 2
  have hmajor : Integrable major volume :=
    (hF.const_mul (2 * q ^ 2)).add (hR.const_mul 2)
  have hpoint : ∀ x,
      ((q * Fₛ x + Rₛ x) - (q * Fₜ x + Rₜ x)) ^ 2 ≤ major x := by
    intro x
    dsimp only [major]
    have hsquare :
        (q * (Fₛ x - Fₜ x) + (Rₛ x - Rₜ x)) ^ 2 ≤
          2 * (q * (Fₛ x - Fₜ x)) ^ 2 +
            2 * (Rₛ x - Rₜ x) ^ 2 := by
      nlinarith [sq_nonneg
        (q * (Fₛ x - Fₜ x) - (Rₛ x - Rₜ x))]
    convert hsquare using 1 <;> ring
  have hout : Integrable (fun x =>
      ((q * Fₛ x + Rₛ x) - (q * Fₜ x + Rₜ x)) ^ 2) volume := by
    refine hmajor.mono' (hout_meas.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ,
        ((q * Fₛ x + Rₛ x) - (q * Fₜ x + Rₜ x)) ^ 2) ≤
        ∫ x : ℝ, major x := integral_mono hout hmajor hpoint
    _ = 2 * q ^ 2 * (∫ x : ℝ, (Fₛ x - Fₜ x) ^ 2) +
          2 * (∫ x : ℝ, (Rₛ x - Rₜ x) ^ 2) := by
      dsimp only [major]
      rw [integral_add, integral_const_mul, integral_const_mul]
      · exact hF.const_mul _
      · exact hR.const_mul _
    _ ≤ 2 * q ^ 2 * (CF * rho ^ 2) + 2 * (CR * rho ^ 2) := by
      gcongr
    _ = 2 * (q ^ 2 * CF + CR) * rho ^ 2 := by ring
/-- Quantitative expanded generator-forcing closure from independently
estimated flux and reaction differences. -/
theorem weightedGeneratorForcingExpandedTrajectory_sub_sq_data_of_flux_reaction_modulus
    (p : CMParams) (eta : ℝ)
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {W Wx Z Zx : ℝ → ℝ → ℝ} {s t CF CR rho : ℝ}
    (hCF : 0 ≤ CF) (hCR : 0 ≤ CR) (hrho : 0 ≤ rho)
    (hflux_meas : ∀ q, AEStronglyMeasurable
      (weightedFluxDerivativeExpandedTrajectory
        p eta u v U W Wx Z Zx q) volume)
    (hreact_meas : ∀ q, AEStronglyMeasurable
      (weightedReactionExpandedTrajectory p u U W q) volume)
    (hflux : Integrable (fun x =>
      (weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx s x -
        weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx t x) ^ 2) volume)
    (hreact : Integrable (fun x =>
      (weightedReactionExpandedTrajectory p u U W s x -
        weightedReactionExpandedTrajectory p u U W t x) ^ 2) volume)
    (hflux_bound : (∫ x : ℝ,
      (weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx s x -
        weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx t x) ^ 2) ≤ CF * rho ^ 2)
    (hreact_bound : (∫ x : ℝ,
      (weightedReactionExpandedTrajectory p u U W s x -
        weightedReactionExpandedTrajectory p u U W t x) ^ 2) ≤
          CR * rho ^ 2) :
    Integrable (fun x =>
      (weightedGeneratorForcingExpandedTrajectory
          p eta u v U W Wx Z Zx s x -
        weightedGeneratorForcingExpandedTrajectory
          p eta u v U W Wx Z Zx t x) ^ 2) volume ∧
      (∫ x : ℝ,
        (weightedGeneratorForcingExpandedTrajectory
            p eta u v U W Wx Z Zx s x -
          weightedGeneratorForcingExpandedTrajectory
            p eta u v U W Wx Z Zx t x) ^ 2) ≤
        2 * (p.χ ^ 2 * CF + CR) * rho ^ 2 := by
  have hout_meas : AEStronglyMeasurable (fun x =>
      (-p.χ * weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx s x +
        weightedReactionExpandedTrajectory p u U W s x) -
      (-p.χ * weightedFluxDerivativeExpandedTrajectory
          p eta u v U W Wx Z Zx t x +
        weightedReactionExpandedTrajectory p u U W t x)) volume :=
    (((hflux_meas s).const_mul (-p.χ)).add (hreact_meas s)).sub
      (((hflux_meas t).const_mul (-p.χ)).add (hreact_meas t))
  simpa [weightedGeneratorForcingExpandedTrajectory] using
    (integral_const_mul_add_sub_sq_data_of_modulus
      hCF hCR hrho hout_meas hflux hreact hflux_bound hreact_bound)
/-- A concrete square-integral modulus is an unsquared modulus for the
canonical `L²` section. -/
theorem wholeLineRealL2Section_norm_sub_le_of_integral_sub_sq_le_modulus
    {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q, AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q, Integrable (fun x => g q x ^ 2) volume)
    {s t C rho : ℝ} (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hbound : (∫ x : ℝ, (g s x - g t x) ^ 2) ≤ C * rho ^ 2) :
    ‖wholeLineRealL2Section g hg_meas hg_sq s -
        wholeLineRealL2Section g hg_meas hg_sq t‖ ≤ Real.sqrt C * rho := by
  have hnorm := wholeLineRealL2Section_norm_sub_sq g hg_meas hg_sq s t
  have hsqrt : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC
  have hright : 0 ≤ Real.sqrt C * rho :=
    mul_nonneg (Real.sqrt_nonneg C) hrho
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  rw [hnorm]
  calc
    (∫ x : ℝ, (g s x - g t x) ^ 2) ≤ C * rho ^ 2 := hbound
    _ = (Real.sqrt C * rho) ^ 2 := by rw [mul_pow, hsqrt]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- On every square-integrable measurable field, the total lift is the
canonical lift and hence realizes the field almost everywhere. -/
theorem wholeLineRealL2Total_coe_ae
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ((wholeLineRealL2Total f : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f := by
  rw [wholeLineRealL2Total, dif_pos ⟨hf_meas, hf_sq⟩]
  exact wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf_sq
/-- The norm of an `L²` class is the square integral of any real pointwise
representative. -/
theorem wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
    (Z : WholeLineRealL2) {f : ℝ → ℝ}
    (hrep : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f) :
    ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [pow_two] using hinner.symm
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The clamped canonical trajectory represents the scalar field at the
clamped time.  The hypotheses are required only on the closed window. -/
theorem wholeLineRealL2PositiveWindowTrajectory_coe_ae
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    (s : ℝ) :
    (((wholeLineRealL2PositiveWindowTrajectory hab g s : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      g (Set.projIcc a b hab s)) := by
  exact wholeLineRealL2Total_coe_ae _
    (hg_meas _ (Set.projIcc a b hab s).2)
    (hg_sq _ (Set.projIcc a b hab s).2)
/-- On the physical window the time clamp is the identity. -/
theorem wholeLineRealL2PositiveWindowTrajectory_coe_ae_of_mem
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (((wholeLineRealL2PositiveWindowTrajectory hab g s : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume] g s) := by
  simpa only [Set.projIcc_of_mem hab hs] using
    wholeLineRealL2PositiveWindowTrajectory_coe_ae
      hab hg_meas hg_sq s
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The natural clamped trajectory represents the physical forcing almost
everywhere at every time in the physical window. -/
theorem weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_coe_ae
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hF_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable
        (weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q) volume)
    (hF_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ =>
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) volume)
    {q : ℝ} (hq : q ∈ Set.Icc a b) :
    (((weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
          p eta c u v U V hab q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q) := by
  exact wholeLineRealL2PositiveWindowTrajectory_coe_ae_of_mem
    hab hF_meas hF_sq hq
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Any concrete function represented almost everywhere by an element of
`WholeLineRealL2` has an integrable square. -/
theorem integrable_sq_of_wholeLineRealL2_ae_eq
    (Z : WholeLineRealL2) {w : ℝ → ℝ}
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume] w)) :
    Integrable (fun x : ℝ => w x ^ 2) volume := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  refine hZsq.congr ?_
  filter_upwards [hrep] with x hx
  exact congrArg (fun z : ℝ => z ^ 2) hx
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Square integrability is stable under subtraction. -/
theorem integrable_sq_sub_of_integrable_sq
    {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hf : Integrable (fun x => f x ^ 2) volume)
    (hg : Integrable (fun x => g x ^ 2) volume) :
    Integrable (fun x => (f x - g x) ^ 2) volume := by
  have hfMem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf_meas).2 hf
  have hgMem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hg_meas).2 hg
  exact (memLp_two_iff_integrable_sq (hf_meas.sub hg_meas)).1
    (hfMem.sub hgMem)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A scalar square-modulus estimate on the physical window is the
corresponding norm modulus for the canonical time-clamped `L²` trajectory.
-/
theorem wholeLineRealL2PositiveWindowTrajectory_norm_sub_le_of_integral_sub_sq_le_modulus
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    {s t C rho : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hbound : (∫ x : ℝ, (g s x - g t x) ^ 2) ≤ C * rho ^ 2) :
    ‖wholeLineRealL2PositiveWindowTrajectory hab g s -
        wholeLineRealL2PositiveWindowTrajectory hab g t‖ ≤
      Real.sqrt C * rho := by
  let tau : ℝ → ℝ := fun q => (Set.projIcc a b hab q : ℝ)
  let gc : ℝ → ℝ → ℝ := fun q => g (tau q)
  have htau_mem : ∀ q, tau q ∈ Set.Icc a b :=
    fun q => (Set.projIcc a b hab q).2
  have hgc_meas : ∀ q, AEStronglyMeasurable (gc q) volume :=
    fun q => hg_meas (tau q) (htau_mem q)
  have hgc_sq : ∀ q, Integrable (fun x : ℝ => gc q x ^ 2) volume :=
    fun q => hg_sq (tau q) (htau_mem q)
  have heq : wholeLineRealL2PositiveWindowTrajectory hab g =
      wholeLineRealL2Section gc hgc_meas hgc_sq := by
    funext q
    rw [wholeLineRealL2PositiveWindowTrajectory, wholeLineRealL2Total,
      dif_pos ⟨hgc_meas q, hgc_sq q⟩]
    rfl
  rw [heq]
  have htaus : tau s = s := by
    dsimp only [tau]
    exact congrArg Subtype.val (Set.projIcc_of_mem hab hs)
  have htaut : tau t = t := by
    dsimp only [tau]
    exact congrArg Subtype.val (Set.projIcc_of_mem hab ht)
  apply wholeLineRealL2Section_norm_sub_le_of_integral_sub_sq_le_modulus
    hgc_meas hgc_sq hC hrho
  simpa only [gc, htaus, htaut] using hbound
/-- Positive-window form of the exact-weight forcing estimate.  The common
modulus `rho` is deliberately abstract: in particular, no square-root time
modulus is asserted for subquadratic sensitivity exponents.  Only the final
forcing representatives are required to be square-integrable on the
physical window.  The signal difference moduli are produced internally by
the frozen resolver. -/
theorem
    expandedForcingWindow_norm_sub_le_of_population_H1_modulus
    (p : CMParams) {M eta a b s t rho : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {K₁ K₂ K₃ K₄ KR D₁ D₂ DR : ℝ}
    {EW EWx EZ EZx HW HWx : ℝ}
    (hab : a ≤ b) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (hvDiff : ∀ q, Differentiable ℝ (v q))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hKR : 0 ≤ KR)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hDR : 0 ≤ DR)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hEZ : 0 ≤ EZ) (hEZx : 0 ≤ EZx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx) (hrho : 0 ≤ rho)
    (hB₁_bound : ∀ x, |fluxB1 p u v s x| ≤ K₁)
    (hB₁_diff : ∀ x,
      |fluxB1 p u v s x - fluxB1 p u v t x| ≤ D₁ * rho)
    (hB₂_bound : ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U s x| ≤ K₂)
    (hB₂_diff : ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U s x -
        weightedFluxPopulationCoefficient p eta u v U t x| ≤ D₂ * rho)
    (hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃)
    (hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄)
    (hR_bound : ∀ x, |1 - meanA (1 + p.α) u U s x| ≤ KR)
    (hR_diff : ∀ x,
      |(1 - meanA (1 + p.α) u U s x) -
        (1 - meanA (1 + p.α) u U t x)| ≤ DR * rho)
    (hB₁_meas : ∀ q, AEStronglyMeasurable (fluxB1 p u v q) volume)
    (hB₂_meas : ∀ q, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta u v U q) volume)
    (hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hR_meas : ∀ q, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) u U q x) volume)
    (hW_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulation eta u U q) volume)
    (hWx_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulationX eta u U q) volume)
    (hZ_meas : ∀ q, AEStronglyMeasurable
      (weightedSignal eta v V q) volume)
    (hZx_meas : ∀ q, AEStronglyMeasurable
      (weightedSignalX eta v V q) volume)
    (hF_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedGeneratorForcingExpandedTrajectory p eta u v U
        (weightedPopulation eta u U)
        (weightedPopulationX eta u U)
        (weightedSignal eta v V)
        (weightedSignalX eta v V) q) volume)
    (hF_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcingExpandedTrajectory p eta u v U
        (weightedPopulation eta u U)
        (weightedPopulationX eta u U)
        (weightedSignal eta v V)
        (weightedSignalX eta v V) q x ^ 2) volume)
    (hW_diff : Integrable (fun x =>
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) volume)
    (hWx_diff : Integrable (fun x =>
      (weightedPopulationX eta u U s x -
        weightedPopulationX eta u U t x) ^ 2) volume)
    (hW_t : Integrable (fun x => weightedPopulation eta u U t x ^ 2) volume)
    (hWx_t : Integrable (fun x => weightedPopulationX eta u U t x ^ 2) volume)
    (hZ_t : Integrable (fun x => weightedSignal eta v V t x ^ 2) volume)
    (hZx_t : Integrable (fun x => weightedSignalX eta v V t x ^ 2) volume)
    (hW_diff_bound : (∫ x : ℝ,
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) ≤ HW ^ 2 * rho ^ 2)
    (hWx_diff_bound : (∫ x : ℝ,
      (weightedPopulationX eta u U s x -
        weightedPopulationX eta u U t x) ^ 2) ≤ HWx ^ 2 * rho ^ 2)
    (hW_t_bound : (∫ x : ℝ,
      weightedPopulation eta u U t x ^ 2) ≤ EW ^ 2)
    (hWx_t_bound : (∫ x : ℝ,
      weightedPopulationX eta u U t x ^ 2) ≤ EWx ^ 2)
    (hZ_t_bound : (∫ x : ℝ,
      weightedSignal eta v V t x ^ 2) ≤ EZ ^ 2)
    (hZx_t_bound : (∫ x : ℝ,
      weightedSignalX eta v V t x ^ 2) ≤ EZx ^ 2) :
    let HZ := Real.sqrt (weightedResolverVFactor p M eta) * HW
    let HZx := Real.sqrt (weightedResolverVxFactor p M eta) * HW
    ‖wholeLineRealL2PositiveWindowTrajectory hab
          (weightedGeneratorForcingExpandedTrajectory p eta u v U
            (weightedPopulation eta u U)
            (weightedPopulationX eta u U)
            (weightedSignal eta v V)
            (weightedSignalX eta v V)) s -
        wholeLineRealL2PositiveWindowTrajectory hab
          (weightedGeneratorForcingExpandedTrajectory p eta u v U
            (weightedPopulation eta u U)
            (weightedPopulationX eta u U)
            (weightedSignal eta v V)
            (weightedSignalX eta v V)) t‖ ≤
      Real.sqrt (weightedGeneratorForcingHolderSquareConst p
        K₁ K₂ K₃ K₄ KR D₁ D₂ DR EWx EW HWx HW HZx HZ) * rho := by
  dsimp only
  let RV := weightedResolverVFactor p M eta
  let RVx := weightedResolverVxFactor p M eta
  let HZ := Real.sqrt RV * HW
  let HZx := Real.sqrt RVx * HW
  have hRV : 0 ≤ RV := by
    dsimp only [RV, weightedResolverVFactor]
    exact div_nonneg
      (mul_nonneg (sq_nonneg p.γ) (Real.rpow_nonneg (zero_le_one.trans hM) _))
      (sq_nonneg (1 - eta))
  have hetaSq : eta ^ 2 < 1 := by
    have hprod : 0 < (1 - eta) * (1 + eta) :=
      mul_pos (sub_pos.mpr heta1) (by linarith)
    nlinarith
  have hRVx : 0 ≤ RVx := by
    dsimp only [RVx, weightedResolverVxFactor]
    exact div_nonneg
      (mul_nonneg (sq_nonneg p.γ) (Real.rpow_nonneg (zero_le_one.trans hM) _))
      (sub_nonneg.mpr hetaSq.le)
  have hHZ : 0 ≤ HZ := mul_nonneg (Real.sqrt_nonneg _) hHW
  have hHZx : 0 ≤ HZx := mul_nonneg (Real.sqrt_nonneg _) hHW
  have hresolver := weightedSignal_sub_sq_data_of_population_modulus
    p (U := U) (V := V) hM heta heta1 huC huM hvEq hvDiff
      hHW hrho hW_diff hW_diff_bound
  have hZ_diff_bound : (∫ x : ℝ,
      (weightedSignal eta v V s x -
        weightedSignal eta v V t x) ^ 2) ≤ HZ ^ 2 * rho ^ 2 := by
    calc
      _ ≤ RV * HW ^ 2 * rho ^ 2 := by simpa only [RV] using hresolver.2.2.1
      _ = HZ ^ 2 * rho ^ 2 := by
        dsimp only [HZ]
        rw [mul_pow, Real.sq_sqrt hRV]
  have hZx_diff_bound : (∫ x : ℝ,
      (weightedSignalX eta v V s x -
        weightedSignalX eta v V t x) ^ 2) ≤ HZx ^ 2 * rho ^ 2 := by
    calc
      _ ≤ RVx * HW ^ 2 * rho ^ 2 := by simpa only [RVx] using hresolver.2.2.2
      _ = HZx ^ 2 * rho ^ 2 := by
        dsimp only [HZx]
        rw [mul_pow, Real.sq_sqrt hRVx]
  have hflux :=
    weightedFluxDerivativeExpandedTrajectory_sub_sq_data_of_modulus
      p eta hK₁ hK₂ hK₃ hK₄ hD₁ hD₂ hEW hEWx hEZ hEZx
        hHW hHWx hHZ hHZx hrho hB₁_bound hB₁_diff hB₂_bound hB₂_diff
        hB₃_bound hB₄_bound hB₁_meas hB₂_meas hB₃_meas hB₄_meas
        hW_meas hWx_meas hZ_meas hZx_meas hW_diff hWx_diff
        hresolver.1 hresolver.2.1 hW_t hWx_t hZ_t hZx_t
        hW_diff_bound hWx_diff_bound hZ_diff_bound hZx_diff_bound
        hW_t_bound hWx_t_bound hZ_t_bound hZx_t_bound
  have hreact :=
    weightedReactionExpandedTrajectory_sub_sq_data_of_modulus
      p hKR hDR hEW hHW hrho hR_bound hR_diff hR_meas hW_meas
        hW_diff hW_t hW_diff_bound hW_t_bound
  have hflux_meas : ∀ q, AEStronglyMeasurable
      (weightedFluxDerivativeExpandedTrajectory p eta u v U
        (weightedPopulation eta u U)
        (weightedPopulationX eta u U)
        (weightedSignal eta v V)
        (weightedSignalX eta v V) q) volume := by
    intro q
    exact weightedFluxDerivativeExpandedTrajectory_aestronglyMeasurable
      p eta q (hB₁_meas q) (hB₂_meas q) hB₃_meas hB₄_meas
        (hW_meas q) (hWx_meas q) (hZ_meas q) (hZx_meas q)
  have hreact_meas : ∀ q, AEStronglyMeasurable
      (weightedReactionExpandedTrajectory p u U
        (weightedPopulation eta u U) q) volume := by
    intro q
    exact weightedReactionExpandedTrajectory_aestronglyMeasurable
      p q (hR_meas q) (hW_meas q)
  let CF := weightedFluxHolderSquareConst
    K₁ K₂ K₃ K₄ D₁ D₂ EWx EW HWx HW HZx HZ
  let CR := weightedReactionHolderSquareConst KR DR EW HW
  let C := weightedGeneratorForcingHolderSquareConst p
    K₁ K₂ K₃ K₄ KR D₁ D₂ DR EWx EW HWx HW HZx HZ
  have hCF : 0 ≤ CF := by
    dsimp only [CF, weightedFluxHolderSquareConst]
    positivity
  have hCR : 0 ≤ CR := by
    dsimp only [CR, weightedReactionHolderSquareConst]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C, weightedGeneratorForcingHolderSquareConst]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (sq_nonneg p.χ) hCF) hCR)
  have hforcing :=
    weightedGeneratorForcingExpandedTrajectory_sub_sq_data_of_flux_reaction_modulus
      p eta hCF hCR hrho hflux_meas hreact_meas hflux.1 hreact.1
        (by simpa only [CF, weightedFluxHolderSquareConst] using hflux.2)
        (by simpa only [CR, weightedReactionHolderSquareConst] using hreact.2)
  apply wholeLineRealL2PositiveWindowTrajectory_norm_sub_le_of_integral_sub_sq_le_modulus
    hab hF_meas hF_sq hs ht hC hrho
  simpa only [C, weightedGeneratorForcingHolderSquareConst] using hforcing.2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem forcingTimeExponent_pos (p : CMParams) :
    0 < forcingTimeExponent p := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
    norm_num
  · rw [if_neg hm]
    have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    have hmin : 0 < min (1 : ℝ) (p.m - 1) :=
      lt_min zero_lt_one (by linarith)
    positivity
theorem forcingTimeExponent_le_half (p : CMParams) :
    forcingTimeExponent p ≤ 1 / 2 := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
  · rw [if_neg hm]
    have hmin : min (1 : ℝ) (p.m - 1) ≤ 1 := min_le_left _ _
    linarith
/-- On a unit time scale, every square-root modulus is also a modulus with
the natural forcing exponent. -/
theorem rpow_half_le_rpow_forcingTimeExponent
    (p : CMParams) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d ^ (1 / 2 : ℝ) ≤ d ^ forcingTimeExponent p := by
  exact Real.rpow_le_rpow_of_exponent_ge' hd0 hd1
    (forcingTimeExponent_pos p).le
    (forcingTimeExponent_le_half p)
/-- Every secant with exponent at least two is Lipschitz in its moving
endpoint, hence has the weaker natural forcing modulus. -/
theorem meanCoefficient_sub_abs_le_forcingTimeExponent_of_two_le
    (p : CMParams) {beta M Hu d s t r : ℝ}
    (hbeta : 2 ≤ beta) (hM : 0 ≤ M) (hHu : 0 ≤ Hu)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) M)
    (ht : t ∈ Set.Icc (0 : ℝ) M)
    (hr : r ∈ Set.Icc (0 : ℝ) M)
    (hHolder : |s - t| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    |meanCoefficient beta s r - meanCoefficient beta t r| ≤
      (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ forcingTimeExponent p := by
  have hsec := four_profile_secant_difference_bound_of_two_le
    (m := beta) (M := M) (a2 := s) (b2 := t) (a1 := r) (b1 := r)
      hbeta hM hs ht hr hr
  have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
  calc
    |meanCoefficient beta s r - meanCoefficient beta t r| ≤
        beta * (beta - 1) * M ^ (beta - 2) * |s - t| := by
      simpa using hsec
    _ ≤ beta * (beta - 1) * M ^ (beta - 2) *
        (Hu * d ^ (1 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hHolder
        (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (Real.rpow_nonneg hM _))
    _ = (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ (1 / 2 : ℝ) := by ring
    _ ≤ (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ forcingTimeExponent p := by
      exact mul_le_mul_of_nonneg_left hhalf
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (Real.rpow_nonneg hM _)) hHu)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem rpowSensitivityWindowConst_nonneg
    (p : CMParams) {M Hu : ℝ} (hM : 0 ≤ M) (hHu : 0 ≤ Hu) :
    0 ≤ rpowSensitivityWindowConst p M Hu := by
  unfold rpowSensitivityWindowConst
  split_ifs with hm hm2
  · exact le_rfl
  · exact Real.rpow_nonneg hHu _
  · exact mul_nonneg
      (mul_nonneg (by linarith [p.hm]) (Real.rpow_nonneg hM _)) hHu
/-- Fixed-constant form of the power-sensitivity estimate. -/
theorem rpow_sensitivity_time_modulus_le_windowConst
    (p : CMParams) {M Hu d s t : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| ≤
        rpowSensitivityWindowConst p M Hu *
          d ^ forcingTimeExponent p := by
  by_cases hm : p.m = 1
  · intro x
    simp [rpowSensitivityWindowConst, forcingTimeExponent, hm]
  · have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    by_cases hm2 : p.m < 2
    · intro x
      have hp := abs_nonneg_rpow_sub_rpow_le_abs_sub_rpow
        (a := u s x) (b := u t x) (q := p.m - 1)
          (huM s x).1 (huM t x).1 (by linarith) (by linarith)
      have hbase := Real.rpow_le_rpow (abs_nonneg _)
        (huHolder x) (by linarith : 0 ≤ p.m - 1)
      calc
        |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| ≤
            |u s x - u t x| ^ (p.m - 1) := hp
        _ ≤ (Hu * d ^ (1 / 2 : ℝ)) ^ (p.m - 1) := hbase
        _ = Hu ^ (p.m - 1) * d ^ ((p.m - 1) / 2) := by
          rw [Real.mul_rpow hHu (Real.rpow_nonneg hd0 _),
            ← Real.rpow_mul hd0]
          congr 1
          ring_nf
        _ = rpowSensitivityWindowConst p M Hu *
            d ^ forcingTimeExponent p := by
          simp only [rpowSensitivityWindowConst,
            forcingTimeExponent, hm, hm2, if_false, if_true]
          rw [min_eq_right (by linarith : p.m - 1 ≤ 1)]
    · have hm2' : 2 ≤ p.m := le_of_not_gt hm2
      intro x
      have hp := abs_rpow_sub_rpow_le_of_mem_Icc
        (gamma := p.m - 1) (M := M) (by linarith) hM
          (huM s x) (huM t x)
      have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
      calc
        |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| ≤
            (p.m - 1) * M ^ (p.m - 2) * |u s x - u t x| := by
          rw [show p.m - 1 - 1 = p.m - 2 by ring] at hp
          exact hp
        _ ≤ (p.m - 1) * M ^ (p.m - 2) *
            (Hu * d ^ (1 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (huHolder x)
            (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))
        _ ≤ rpowSensitivityWindowConst p M Hu *
            d ^ forcingTimeExponent p := by
          simp only [rpowSensitivityWindowConst, hm, hm2,
            if_false]
          have hcoef : 0 ≤ (p.m - 1) * M ^ (p.m - 2) * Hu := by
            exact mul_nonneg
              (mul_nonneg (by linarith) (Real.rpow_nonneg hM _)) hHu
          calc
            (p.m - 1) * M ^ (p.m - 2) *
                (Hu * d ^ (1 / 2 : ℝ)) =
              ((p.m - 1) * M ^ (p.m - 2) * Hu) *
                d ^ (1 / 2 : ℝ) := by ring
            _ ≤ ((p.m - 1) * M ^ (p.m - 2) * Hu) *
                d ^ forcingTimeExponent p :=
              mul_le_mul_of_nonneg_left hhalf hcoef
theorem meanASensitivityWindowConst_nonneg
    (p : CMParams) {M Hu : ℝ} (hM : 0 ≤ M) (hHu : 0 ≤ Hu) :
    0 ≤ meanASensitivityWindowConst p M Hu := by
  unfold meanASensitivityWindowConst
  split_ifs with hm hm2
  · exact le_rfl
  · exact mul_nonneg (by linarith [p.hm]) (Real.rpow_nonneg hHu _)
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by linarith [p.hm]) (by linarith [p.hm]))
        (Real.rpow_nonneg hM _)) hHu
theorem fluxB1TimeWindowConst_nonneg
    (p : CMParams) {M Hu : ℝ} (hM : 0 ≤ M) (hHu : 0 ≤ Hu) :
    0 ≤ fluxB1TimeWindowConst p M Hu := by
  unfold fluxB1TimeWindowConst
  exact mul_nonneg (by linarith [p.hm])
    (add_nonneg
      (mul_nonneg
        (mul_nonneg (rpowLip_nonneg p.hγ hM) hHu)
        (Real.rpow_nonneg hM _))
      (mul_nonneg (Real.rpow_nonneg hM _)
        (rpowSensitivityWindowConst_nonneg p hM hHu)))
/-- Fixed-constant `b₁` modulus for one pair of times. -/
theorem fluxB1_time_modulus_le_windowConst
    (p : CMParams) {M Hu d s t : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |fluxB1 p u v s x - fluxB1 p u v t x| ≤
        fluxB1TimeWindowConst p M Hu *
          d ^ forcingTimeExponent p := by
  let Cp := rpowSensitivityWindowConst p M Hu
  let Lγ : ℝ := rpowLip p.γ M
  let rho : ℝ := d ^ forcingTimeExponent p
  have hCp : 0 ≤ Cp := by
    exact rpowSensitivityWindowConst_nonneg p hM hHu
  have hp := rpow_sensitivity_time_modulus_le_windowConst
    p hM hHu hd0 hd1 huM huHolder
  have hLγ : 0 ≤ Lγ := rpowLip_nonneg p.hγ hM
  have hrho : 0 ≤ rho := Real.rpow_nonneg hd0 _
  have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
  intro x
  have hvxDiff0 := frozenElliptic_deriv_diff_uniform_abs_le p hM
    (huC s) (huC t) (huM s) (huM t) huHolder x
  have hvxDiff : |deriv (v s) x - deriv (v t) x| ≤
      Lγ * Hu * rho := by
    rw [hvEq s, hvEq t]
    calc
      |deriv (frozenElliptic p (u s)) x -
          deriv (frozenElliptic p (u t)) x| ≤
          Lγ * (Hu * d ^ (1 / 2 : ℝ)) := by
        simpa only [Lγ] using hvxDiff0
      _ = (Lγ * Hu) * d ^ (1 / 2 : ℝ) := by ring
      _ ≤ (Lγ * Hu) * rho :=
        mul_le_mul_of_nonneg_left hhalf (mul_nonneg hLγ hHu)
      _ = Lγ * Hu * rho := by ring
  have hvxT : |deriv (v t) x| ≤ M ^ p.γ := by
    rw [hvEq t]
    exact frozenElliptic_deriv_abs_le_rpow_of_Icc p hM
      (huC t) (huM t) x
  have huPowS : |(u s x) ^ (p.m - 1)| ≤ M ^ (p.m - 1) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (huM s x).1 _)]
    exact Real.rpow_le_rpow (huM s x).1 (huM s x).2
      (by linarith [p.hm])
  have hsplit :
      deriv (v s) x * (u s x) ^ (p.m - 1) -
          deriv (v t) x * (u t x) ^ (p.m - 1) =
        (deriv (v s) x - deriv (v t) x) *
            (u s x) ^ (p.m - 1) +
          deriv (v t) x *
            ((u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)) := by
    ring
  unfold fluxB1
  rw [show p.m * deriv (v s) x * (u s x) ^ (p.m - 1) -
      p.m * deriv (v t) x * (u t x) ^ (p.m - 1) =
        p.m * (deriv (v s) x * (u s x) ^ (p.m - 1) -
          deriv (v t) x * (u t x) ^ (p.m - 1)) by ring,
    hsplit, abs_mul, abs_of_nonneg (by linarith [p.hm])]
  calc
    p.m * |(deriv (v s) x - deriv (v t) x) *
          (u s x) ^ (p.m - 1) +
        deriv (v t) x *
          ((u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1))| ≤
      p.m *
        (|deriv (v s) x - deriv (v t) x| *
            |(u s x) ^ (p.m - 1)| +
          |deriv (v t) x| *
            |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)|) := by
      exact mul_le_mul_of_nonneg_left
        (by
          simpa only [abs_mul] using
            (abs_add_le
              ((deriv (v s) x - deriv (v t) x) *
                (u s x) ^ (p.m - 1))
              (deriv (v t) x *
                ((u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)))))
        (by linarith [p.hm])
    _ ≤ p.m * ((Lγ * Hu * rho) * M ^ (p.m - 1) +
          M ^ p.γ * (Cp * rho)) := by
      have ht1 :
          |deriv (v s) x - deriv (v t) x| *
              |(u s x) ^ (p.m - 1)| ≤
            (Lγ * Hu * rho) * M ^ (p.m - 1) :=
        mul_le_mul hvxDiff huPowS (abs_nonneg _)
          (mul_nonneg (mul_nonneg hLγ hHu) hrho)
      have ht2 :
          |deriv (v t) x| *
              |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| ≤
            M ^ p.γ * (Cp * rho) := by
        exact mul_le_mul hvxT (by simpa only [Cp, rho] using hp x)
          (abs_nonneg _) (Real.rpow_nonneg hM _)
      exact mul_le_mul_of_nonneg_left (add_le_add ht1 ht2)
        (by linarith [p.hm])
    _ = fluxB1TimeWindowConst p M Hu *
        d ^ forcingTimeExponent p := by
      dsimp only [fluxB1TimeWindowConst, Cp, Lγ, rho]
      ring
theorem reactionTimeWindowConst_nonneg
    (p : CMParams) {M Hu : ℝ} (hM : 0 ≤ M) (hHu : 0 ≤ Hu) :
    0 ≤ reactionTimeWindowConst p M Hu := by
  unfold reactionTimeWindowConst
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (by linarith [p.hα]) (le_trans zero_le_one p.hα))
      (Real.rpow_nonneg hM _)) hHu
/-- Fixed-constant reaction coefficient modulus for one time pair. -/
theorem reactionCoefficient_time_modulus_le_windowConst
    (p : CMParams) {M Hu d s t : ℝ}
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |(1 - meanA (1 + p.α) u U s x) -
        (1 - meanA (1 + p.α) u U t x)| ≤
          reactionTimeWindowConst p M Hu *
            d ^ forcingTimeExponent p := by
  intro x
  have hsec :=
    meanCoefficient_sub_abs_le_forcingTimeExponent_of_two_le
      p (beta := 1 + p.α) (M := M) (Hu := Hu) (d := d)
        (s := u s x) (t := u t x) (r := U x)
        (by linarith [p.hα]) hM hHu hd0 hd1
        (huM s x) (huM t x) (hUM x) (huHolder x)
  unfold meanA
  rw [show
      (1 - meanCoefficient (1 + p.α) (u s x) (U x)) -
          (1 - meanCoefficient (1 + p.α) (u t x) (U x)) =
        meanCoefficient (1 + p.α) (u t x) (U x) -
          meanCoefficient (1 + p.α) (u s x) (U x) by ring,
    abs_sub_comm]
  have halpha : 1 + p.α - 1 = p.α := by ring
  have hpow : 1 + p.α - 2 = p.α - 1 := by ring
  simpa only [reactionTimeWindowConst, halpha, hpow] using hsec
theorem fluxB2TimeWindowConst_nonneg
    (p : CMParams) {M Hu Blog : ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hBlog : 0 ≤ Blog) :
    0 ≤ fluxB2TimeWindowConst p M Hu Blog := by
  unfold fluxB2TimeWindowConst
  exact mul_nonneg (mul_nonneg (by linarith [p.hm]) hBlog)
    (add_nonneg
      (mul_nonneg
        (mul_nonneg (rpowLip_nonneg p.hγ hM) hHu)
        (mul_nonneg (by linarith [p.hm]) (Real.rpow_nonneg hM _)))
      (mul_nonneg (Real.rpow_nonneg hM _)
        (add_nonneg
          (meanASensitivityWindowConst_nonneg p hM hHu)
          (rpowSensitivityWindowConst_nonneg p hM hHu))))
theorem correctedChemZeroTimeWindowConst_nonneg
    (p : CMParams) {M Hu : ℝ} (hM : 0 ≤ M) (hHu : 0 ≤ Hu) :
    0 ≤ correctedChemZeroTimeWindowConst p M Hu := by
  unfold correctedChemZeroTimeWindowConst
  exact add_nonneg
    (add_nonneg
      (mul_nonneg
        (mul_nonneg (rpowLip_nonneg p.hγ hM) hHu)
        (mul_nonneg (by linarith [p.hm]) (Real.rpow_nonneg hM _)))
      (mul_nonneg (Real.rpow_nonneg hM _)
        (meanASensitivityWindowConst_nonneg p hM hHu)))
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (by linarith [p.hm, p.hγ])
          (by linarith [p.hm, p.hγ]))
        (Real.rpow_nonneg hM _)) hHu)
theorem weightedFluxPopulationTimeWindowConst_nonneg
    (p : CMParams) {M eta Hu Blog : ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hBlog : 0 ≤ Blog) :
    0 ≤ weightedFluxPopulationTimeWindowConst p M eta Hu Blog := by
  unfold weightedFluxPopulationTimeWindowConst
  exact add_nonneg
    (add_nonneg
      (fluxB2TimeWindowConst_nonneg p hM hHu hBlog)
      (correctedChemZeroTimeWindowConst_nonneg p hM hHu))
    (mul_nonneg (abs_nonneg _)
      (fluxB1TimeWindowConst_nonneg p hM hHu))
/-- Fixed-constant modulus for the complete population coefficient. -/
theorem weightedFluxPopulationCoefficient_time_modulus_le_windowConst
    (p : CMParams) {M eta Hu Blog d s t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hBlog : 0 ≤ Blog)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U s x -
          weightedFluxPopulationCoefficient p eta u v U t x| ≤
        weightedFluxPopulationTimeWindowConst p M eta Hu Blog *
          d ^ forcingTimeExponent p := by
  let D1 := fluxB1TimeWindowConst p M Hu
  let DB2 := fluxB2TimeWindowConst p M Hu Blog
  let DC := correctedChemZeroTimeWindowConst p M Hu
  let rho : ℝ := d ^ forcingTimeExponent p
  have hB1 := fluxB1_time_modulus_le_windowConst
    p hM hHu hd0 hd1 huC huM hvEq huHolder
  have hB2 := fluxB2_time_modulus_le_windowConst
    p hM hHu hBlog hd0 hd1 huC huM hUM hUpos hlog hvEq huHolder
  have hC := correctedChemZeroCoefficient_time_modulus_le_windowConst
    p hM hHu hd0 hd1 huC huM hUM hvEq huHolder
  intro x
  unfold weightedFluxPopulationCoefficient
  rw [show
      (fluxB2 p u v U s x +
          correctedChemZeroCoefficient p u v U s x -
          eta * fluxB1 p u v s x) -
        (fluxB2 p u v U t x +
          correctedChemZeroCoefficient p u v U t x -
          eta * fluxB1 p u v t x) =
      (fluxB2 p u v U s x - fluxB2 p u v U t x) +
        (correctedChemZeroCoefficient p u v U s x -
          correctedChemZeroCoefficient p u v U t x) -
        eta * (fluxB1 p u v s x - fluxB1 p u v t x) by ring]
  calc
    |(fluxB2 p u v U s x - fluxB2 p u v U t x) +
        (correctedChemZeroCoefficient p u v U s x -
          correctedChemZeroCoefficient p u v U t x) -
        eta * (fluxB1 p u v s x - fluxB1 p u v t x)| ≤
      |fluxB2 p u v U s x - fluxB2 p u v U t x| +
        |correctedChemZeroCoefficient p u v U s x -
          correctedChemZeroCoefficient p u v U t x| +
        |eta| * |fluxB1 p u v s x - fluxB1 p u v t x| := by
      calc
        |(fluxB2 p u v U s x - fluxB2 p u v U t x) +
            (correctedChemZeroCoefficient p u v U s x -
              correctedChemZeroCoefficient p u v U t x) -
            eta * (fluxB1 p u v s x - fluxB1 p u v t x)| ≤
          |(fluxB2 p u v U s x - fluxB2 p u v U t x) +
            (correctedChemZeroCoefficient p u v U s x -
              correctedChemZeroCoefficient p u v U t x)| +
            |eta * (fluxB1 p u v s x - fluxB1 p u v t x)| :=
          abs_sub _ _
        _ ≤ (|fluxB2 p u v U s x - fluxB2 p u v U t x| +
              |correctedChemZeroCoefficient p u v U s x -
                correctedChemZeroCoefficient p u v U t x|) +
            |eta| * |fluxB1 p u v s x - fluxB1 p u v t x| := by
          gcongr
          · exact abs_add_le _ _
          · rw [abs_mul]
    _ ≤ DB2 * rho + DC * rho + |eta| * (D1 * rho) := by
      exact add_le_add
        (add_le_add
          (by simpa only [DB2, rho] using hB2 x)
          (by simpa only [DC, rho] using hC x))
        (mul_le_mul_of_nonneg_left
          (by simpa only [D1, rho] using hB1 x) (abs_nonneg eta))
    _ = weightedFluxPopulationTimeWindowConst p M eta Hu Blog *
        d ^ forcingTimeExponent p := by
      dsimp only [weightedFluxPopulationTimeWindowConst,
        D1, DB2, DC, rho]
      ring
/-- Any two times in a window of length at most one are at distance at most
one. -/
theorem abs_sub_le_one_of_mem_Icc_of_sub_le_one
    {a b s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hdiam : b - a ≤ 1) :
    |s - t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
/-- One `b₁` modulus constant controls the whole unit-size window. -/
theorem fluxB1_time_modulus_uniform_window
    (p : CMParams) {M Hu a b : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hdiam : b - a ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |u s x - u t x| ≤ Hu * |s - t| ^ (1 / 2 : ℝ)) :
    0 ≤ fluxB1TimeWindowConst p M Hu ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |fluxB1 p u v s x - fluxB1 p u v t x| ≤
        fluxB1TimeWindowConst p M Hu *
          |s - t| ^ forcingTimeExponent p := by
  refine ⟨fluxB1TimeWindowConst_nonneg p hM hHu, ?_⟩
  intro s hs t ht x
  exact fluxB1_time_modulus_le_windowConst p hM hHu
    (abs_nonneg _) (abs_sub_le_one_of_mem_Icc_of_sub_le_one hs ht hdiam)
    huC huM hvEq (huHolder s hs t ht) x
/-- One complete population-coefficient modulus controls the whole
unit-size window. -/
theorem weightedFluxPopulationCoefficient_time_modulus_uniform_window
    (p : CMParams) {M eta Hu Blog a b : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hBlog : 0 ≤ Blog)
    (hdiam : b - a ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |u s x - u t x| ≤ Hu * |s - t| ^ (1 / 2 : ℝ)) :
    0 ≤ weightedFluxPopulationTimeWindowConst p M eta Hu Blog ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U s x -
          weightedFluxPopulationCoefficient p eta u v U t x| ≤
        weightedFluxPopulationTimeWindowConst p M eta Hu Blog *
          |s - t| ^ forcingTimeExponent p := by
  refine ⟨weightedFluxPopulationTimeWindowConst_nonneg
    p hM hHu hBlog, ?_⟩
  intro s hs t ht x
  exact weightedFluxPopulationCoefficient_time_modulus_le_windowConst
    p hM hHu hBlog (abs_nonneg _)
      (abs_sub_le_one_of_mem_Icc_of_sub_le_one hs ht hdiam)
      huC huM hUM hUpos hlog hvEq (huHolder s hs t ht) x
/-- One reaction-coefficient modulus controls the whole unit-size window. -/
theorem reactionCoefficient_time_modulus_uniform_window
    (p : CMParams) {M Hu a b : ℝ}
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hdiam : b - a ≤ 1)
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |u s x - u t x| ≤ Hu * |s - t| ^ (1 / 2 : ℝ)) :
    0 ≤ reactionTimeWindowConst p M Hu ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |(1 - meanA (1 + p.α) u U s x) -
        (1 - meanA (1 + p.α) u U t x)| ≤
          reactionTimeWindowConst p M Hu *
            |s - t| ^ forcingTimeExponent p := by
  refine ⟨reactionTimeWindowConst_nonneg p hM hHu, ?_⟩
  intro s hs t ht x
  exact reactionCoefficient_time_modulus_le_windowConst
    p hM hHu (abs_nonneg _)
      (abs_sub_le_one_of_mem_Icc_of_sub_le_one hs ht hdiam)
      huM hUM (huHolder s hs t ht) x
/-- Fixed-modulus positive-window forcing estimate.  In contrast with a
pairwise existential estimate, `D₁`, `D₂`, `DR`, and the resulting `H` are
fixed before `s` and `t` are quantified. -/
theorem
    exists_expandedForcingWindow_uniform_holder_of_uniform_moduli
    (p : CMParams) {M eta a b : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {K₁ K₂ K₃ K₄ KR D₁ D₂ DR : ℝ}
    {EW EWx EZ EZx HW HWx : ℝ}
    (hab : a ≤ b)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (hvDiff : ∀ q, Differentiable ℝ (v q))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hKR : 0 ≤ KR)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hDR : 0 ≤ DR)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hEZ : 0 ≤ EZ) (hEZx : 0 ≤ EZx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hB₁_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p u v q x| ≤ K₁)
    (hB₁_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |fluxB1 p u v s x - fluxB1 p u v t x| ≤
        D₁ * |s - t| ^ forcingTimeExponent p)
    (hB₂_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U q x| ≤ K₂)
    (hB₂_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U s x -
        weightedFluxPopulationCoefficient p eta u v U t x| ≤
          D₂ * |s - t| ^ forcingTimeExponent p)
    (hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃)
    (hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄)
    (hR_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |1 - meanA (1 + p.α) u U q x| ≤ KR)
    (hR_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |(1 - meanA (1 + p.α) u U s x) -
        (1 - meanA (1 + p.α) u U t x)| ≤
          DR * |s - t| ^ forcingTimeExponent p)
    (hB₁_meas : ∀ q, AEStronglyMeasurable (fluxB1 p u v q) volume)
    (hB₂_meas : ∀ q, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta u v U q) volume)
    (hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hR_meas : ∀ q, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) u U q x) volume)
    (hW_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulation eta u U q) volume)
    (hWx_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulationX eta u U q) volume)
    (hZ_meas : ∀ q, AEStronglyMeasurable
      (weightedSignal eta v V q) volume)
    (hZx_meas : ∀ q, AEStronglyMeasurable
      (weightedSignalX eta v V q) volume)
    (hF_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedGeneratorForcingExpandedTrajectory p eta u v U
        (weightedPopulation eta u U)
        (weightedPopulationX eta u U)
        (weightedSignal eta v V)
        (weightedSignalX eta v V) q) volume)
    (hF_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcingExpandedTrajectory p eta u v U
        (weightedPopulation eta u U)
        (weightedPopulationX eta u U)
        (weightedSignal eta v V)
        (weightedSignalX eta v V) q x ^ 2) volume)
    (hW_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, Integrable (fun x =>
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) volume)
    (hWx_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, Integrable (fun x =>
      (weightedPopulationX eta u U s x -
        weightedPopulationX eta u U t x) ^ 2) volume)
    (hW_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedPopulation eta u U q x ^ 2) volume)
    (hWx_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedPopulationX eta u U q x ^ 2) volume)
    (hZ_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedSignal eta v V q x ^ 2) volume)
    (hZx_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedSignalX eta v V q x ^ 2) volume)
    (hW_diff_bound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (∫ x : ℝ, (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) ≤
        HW ^ 2 * (|s - t| ^ forcingTimeExponent p) ^ 2)
    (hWx_diff_bound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (∫ x : ℝ, (weightedPopulationX eta u U s x -
        weightedPopulationX eta u U t x) ^ 2) ≤
        HWx ^ 2 * (|s - t| ^ forcingTimeExponent p) ^ 2)
    (hW_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedPopulation eta u U q x ^ 2) ≤ EW ^ 2)
    (hWx_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedPopulationX eta u U q x ^ 2) ≤ EWx ^ 2)
    (hZ_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedSignal eta v V q x ^ 2) ≤ EZ ^ 2)
    (hZx_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedSignalX eta v V q x ^ 2) ≤ EZx ^ 2) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖wholeLineRealL2PositiveWindowTrajectory hab
            (weightedGeneratorForcingExpandedTrajectory p eta u v U
              (weightedPopulation eta u U)
              (weightedPopulationX eta u U)
              (weightedSignal eta v V)
              (weightedSignalX eta v V)) s -
          wholeLineRealL2PositiveWindowTrajectory hab
            (weightedGeneratorForcingExpandedTrajectory p eta u v U
              (weightedPopulation eta u U)
              (weightedPopulationX eta u U)
              (weightedSignal eta v V)
              (weightedSignalX eta v V)) t‖ ≤
        H * |s - t| ^ forcingTimeExponent p := by
  let HZ := Real.sqrt (weightedResolverVFactor p M eta) * HW
  let HZx := Real.sqrt (weightedResolverVxFactor p M eta) * HW
  let H := Real.sqrt (weightedGeneratorForcingHolderSquareConst p
    K₁ K₂ K₃ K₄ KR D₁ D₂ DR EWx EW HWx HW HZx HZ)
  refine ⟨H, Real.sqrt_nonneg _, ?_⟩
  intro s hs t ht
  have hrho : 0 ≤ |s - t| ^ forcingTimeExponent p :=
    Real.rpow_nonneg (abs_nonneg _) _
  have hmain :=
    expandedForcingWindow_norm_sub_le_of_population_H1_modulus
      p hab hs ht hM heta heta1 huC huM hvEq hvDiff
        hK₁ hK₂ hK₃ hK₄ hKR hD₁ hD₂ hDR
        hEW hEWx hEZ hEZx hHW hHWx hrho
        (hB₁_bound s hs) (hB₁_diff s hs t ht)
        (hB₂_bound s hs) (hB₂_diff s hs t ht)
        hB₃_bound hB₄_bound (hR_bound s hs) (hR_diff s hs t ht)
        hB₁_meas hB₂_meas hB₃_meas hB₄_meas hR_meas
        hW_meas hWx_meas hZ_meas hZx_meas hF_meas hF_sq
        (hW_diff s hs t ht) (hWx_diff s hs t ht)
        (hW_sq t ht) (hWx_sq t ht) (hZ_sq t ht) (hZx_sq t ht)
        (hW_diff_bound s hs t ht) (hWx_diff_bound s hs t ht)
        (hW_bound t ht) (hWx_bound t ht) (hZ_bound t ht) (hZx_bound t ht)
  simpa only [H, HZ, HZx] using hmain
/-- Natural uniform-window Holder producer for the canonical exact-weight
forcing trajectory.  The three dynamic coefficient constants are explicit
functions of the fixed window data and are selected before the time pair;
the conclusion therefore supplies one Holder constant for the entire
window. -/
theorem
    exists_weightedGeneratorForcingExpandedPositiveWindowL2Trajectory_natural_uniform_holder
    (p : CMParams) {M eta a b Hu Blog : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {K₁ K₂ K₃ K₄ KR : ℝ}
    {EW EWx EZ EZx HW HWx : ℝ}
    (hab : a ≤ b) (hdiam : b - a ≤ 1)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hBlog : 0 ≤ Blog)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (hvDiff : ∀ q, Differentiable ℝ (v q))
    (hHu : 0 ≤ Hu)
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |u s x - u t x| ≤ Hu * |s - t| ^ (1 / 2 : ℝ))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hKR : 0 ≤ KR)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hEZ : 0 ≤ EZ) (hEZx : 0 ≤ EZx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hB₁_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p u v q x| ≤ K₁)
    (hB₂_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta u v U q x| ≤ K₂)
    (hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃)
    (hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄)
    (hR_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |1 - meanA (1 + p.α) u U q x| ≤ KR)
    (hB₁_meas : ∀ q, AEStronglyMeasurable (fluxB1 p u v q) volume)
    (hB₂_meas : ∀ q, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta u v U q) volume)
    (hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hR_meas : ∀ q, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) u U q x) volume)
    (hW_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulation eta u U q) volume)
    (hWx_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulationX eta u U q) volume)
    (hZ_meas : ∀ q, AEStronglyMeasurable
      (weightedSignal eta v V q) volume)
    (hZx_meas : ∀ q, AEStronglyMeasurable
      (weightedSignalX eta v V q) volume)
    (hF_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedGeneratorForcingExpandedTrajectory p eta u v U
        (weightedPopulation eta u U)
        (weightedPopulationX eta u U)
        (weightedSignal eta v V)
        (weightedSignalX eta v V) q) volume)
    (hF_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcingExpandedTrajectory p eta u v U
        (weightedPopulation eta u U)
        (weightedPopulationX eta u U)
        (weightedSignal eta v V)
        (weightedSignalX eta v V) q x ^ 2) volume)
    (hW_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, Integrable (fun x =>
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) volume)
    (hWx_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, Integrable (fun x =>
      (weightedPopulationX eta u U s x -
        weightedPopulationX eta u U t x) ^ 2) volume)
    (hW_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedPopulation eta u U q x ^ 2) volume)
    (hWx_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedPopulationX eta u U q x ^ 2) volume)
    (hZ_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedSignal eta v V q x ^ 2) volume)
    (hZx_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedSignalX eta v V q x ^ 2) volume)
    (hW_diff_bound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (∫ x : ℝ, (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) ≤
        HW ^ 2 * (|s - t| ^ forcingTimeExponent p) ^ 2)
    (hWx_diff_bound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (∫ x : ℝ, (weightedPopulationX eta u U s x -
        weightedPopulationX eta u U t x) ^ 2) ≤
        HWx ^ 2 * (|s - t| ^ forcingTimeExponent p) ^ 2)
    (hW_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedPopulation eta u U q x ^ 2) ≤ EW ^ 2)
    (hWx_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedPopulationX eta u U q x ^ 2) ≤ EWx ^ 2)
    (hZ_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedSignal eta v V q x ^ 2) ≤ EZ ^ 2)
    (hZx_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedSignalX eta v V q x ^ 2) ≤ EZx ^ 2) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖wholeLineRealL2PositiveWindowTrajectory hab
            (weightedGeneratorForcingExpandedTrajectory p eta u v U
              (weightedPopulation eta u U)
              (weightedPopulationX eta u U)
              (weightedSignal eta v V)
              (weightedSignalX eta v V)) s -
          wholeLineRealL2PositiveWindowTrajectory hab
            (weightedGeneratorForcingExpandedTrajectory p eta u v U
              (weightedPopulation eta u U)
              (weightedPopulationX eta u U)
              (weightedSignal eta v V)
              (weightedSignalX eta v V)) t‖ ≤
        H * |s - t| ^ forcingTimeExponent p := by
  let D₁ := fluxB1TimeWindowConst p M Hu
  let D₂ := weightedFluxPopulationTimeWindowConst p M eta Hu Blog
  let DR := reactionTimeWindowConst p M Hu
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hD₁_data := fluxB1_time_modulus_uniform_window
    p hM0 hHu hdiam huC huM hvEq huHolder
  have hD₂_data :=
    weightedFluxPopulationCoefficient_time_modulus_uniform_window
      (eta := eta) p hM0 hHu hBlog hdiam
        huC huM hUM hUpos hlog hvEq huHolder
  have hDR_data := reactionCoefficient_time_modulus_uniform_window
    p hM0 hHu hdiam huM hUM huHolder
  exact
    exists_expandedForcingWindow_uniform_holder_of_uniform_moduli
      p hab hM heta heta1 huC huM hvEq hvDiff
        hK₁ hK₂ hK₃ hK₄ hKR
        (by simpa only [D₁] using hD₁_data.1)
        (by simpa only [D₂] using hD₂_data.1)
        (by simpa only [DR] using hDR_data.1)
        hEW hEWx hEZ hEZx hHW hHWx
        hB₁_bound (by simpa only [D₁] using hD₁_data.2)
        hB₂_bound (by simpa only [D₂] using hD₂_data.2)
        hB₃_bound hB₄_bound hR_bound
        (by simpa only [DR] using hDR_data.2)
        hB₁_meas hB₂_meas hB₃_meas hB₄_meas hR_meas
        hW_meas hWx_meas hZ_meas hZx_meas hF_meas hF_sq
        hW_diff hWx_diff hW_sq hWx_sq hZ_sq hZx_sq
        hW_diff_bound hWx_diff_bound hW_bound hWx_bound hZ_bound hZx_bound
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The square norm of a difference of two `L²` classes is the square
integral of the difference of any chosen pointwise representatives. -/
theorem wholeLineRealL2_norm_sub_sq_eq_integral_sub_sq_of_aeEq
    (Z W : WholeLineRealL2) {f g : ℝ → ℝ}
    (hZ : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f)
    (hW : ((W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g) :
    ‖Z - W‖ ^ 2 = ∫ x : ℝ, (f x - g x) ^ 2 := by
  apply wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
  filter_upwards [Lp.coeFn_sub Z W, hZ, hW] with x hsub hzx hwx
  rw [hsub]
  simp only [Pi.sub_apply, hzx, hwx]
/-- A Hilbert norm-difference estimate transfers to the corresponding
pointwise square-integral estimate. -/
theorem wholeLineIntegral_sub_sq_le_of_norm_sub_le
    (Z W : WholeLineRealL2) {f g : ℝ → ℝ} {A : ℝ}
    (hZ : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f)
    (hW : ((W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g)
    (hA : 0 ≤ A) (hnorm : ‖Z - W‖ ≤ A) :
    (∫ x : ℝ, (f x - g x) ^ 2) ≤ A ^ 2 := by
  rw [← wholeLineRealL2_norm_sub_sq_eq_integral_sub_sq_of_aeEq Z W hZ hW]
  exact (sq_le_sq₀ (norm_nonneg _) hA).2 hnorm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise equality on a closed time window gives equality of the clamped
canonical `L²` trajectories. -/
theorem wholeLineRealL2PositiveWindowTrajectory_congr
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ q ∈ Set.Icc a b, f q = g q) :
    wholeLineRealL2PositiveWindowTrajectory hab f =
      wholeLineRealL2PositiveWindowTrajectory hab g := by
  funext s
  unfold wholeLineRealL2PositiveWindowTrajectory
  rw [hfg _ (Set.projIcc a b hab s).2]
/-- On a classical positive-time window the clamped expanded forcing
trajectory is exactly the natural physical forcing trajectory. -/
theorem weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_eq_expanded
    (p : CMParams) {T eta c a b : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hbT : b < T)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hu : ∀ q ∈ Set.Icc a b, ∀ x, 0 ≤ coMovingPath c u q x)
    (hu2 : ∀ q ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c v q))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) :
    weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
        p eta c u v U V hab =
      wholeLineRealL2PositiveWindowTrajectory hab
        (weightedGeneratorForcingExpandedTrajectory p eta
          (coMovingPath c u) (coMovingPath c v) U
          (weightedPopulation eta (coMovingPath c u) U)
          (weightedPopulationX eta (coMovingPath c u) U)
          (weightedSignal eta (coMovingPath c v) V)
          (weightedSignalX eta (coMovingPath c v) V)) := by
  apply wholeLineRealL2PositiveWindowTrajectory_congr
  intro q hq
  exact
    (weightedGeneratorForcingExpandedTrajectory_fun_eq_generatorForcing
      p hsol (ha.trans_le hq.1) (hq.2.trans_lt hbT) hTW (hu q hq)
        ((hu2 q hq).of_le (by norm_num)) (hv2 q hq)
        (hU2.of_le (by norm_num)) hV2).symm
/-- Any uniform Hölder estimate for the expanded clamped trajectory transfers
verbatim to the natural physical forcing trajectory. -/
theorem exists_weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_holder_of_expanded
    (p : CMParams) {T eta c a b theta : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hbT : b < T)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hu : ∀ q ∈ Set.Icc a b, ∀ x, 0 ≤ coMovingPath c u q x)
    (hu2 : ∀ q ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c v q))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (hholder : ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖wholeLineRealL2PositiveWindowTrajectory hab
              (weightedGeneratorForcingExpandedTrajectory p eta
                (coMovingPath c u) (coMovingPath c v) U
                (weightedPopulation eta (coMovingPath c u) U)
                (weightedPopulationX eta (coMovingPath c u) U)
                (weightedSignal eta (coMovingPath c v) V)
                (weightedSignalX eta (coMovingPath c v) V)) s -
            wholeLineRealL2PositiveWindowTrajectory hab
              (weightedGeneratorForcingExpandedTrajectory p eta
                (coMovingPath c u) (coMovingPath c v) U
                (weightedPopulation eta (coMovingPath c u) U)
                (weightedPopulationX eta (coMovingPath c u) U)
                (weightedSignal eta (coMovingPath c v) V)
                (weightedSignalX eta (coMovingPath c v) V)) t‖ ≤
          H * |s - t| ^ theta) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab s -
            weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab t‖ ≤
          H * |s - t| ^ theta := by
  rw [weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_eq_expanded
    p hab ha hbT hsol hTW hu hu2 hv2 hU2 hV2]
  exact hholder
/-- A positive power modulus on the physical window makes the time-clamped
canonical trajectory globally continuous.  The metric projection onto the
window is nonexpansive, so the same modulus holds after clamping. -/
theorem wholeLineRealL2PositiveWindowTrajectory_continuous_of_holder
    {a b theta H : ℝ} (hab : a ≤ b) (htheta : 0 < theta) (hH : 0 ≤ H)
    {g : ℝ → ℝ → ℝ}
    (hholder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖wholeLineRealL2PositiveWindowTrajectory hab g s -
          wholeLineRealL2PositiveWindowTrajectory hab g t‖ ≤
        H * |s - t| ^ theta) :
    Continuous (wholeLineRealL2PositiveWindowTrajectory hab g) := by
  apply continuous_of_local_rpow_holder htheta
  · intro s t _hst
    let ps : ℝ := (Set.projIcc a b hab s).1
    let pt : ℝ := (Set.projIcc a b hab t).1
    have hps : ps ∈ Set.Icc a b := (Set.projIcc a b hab s).2
    have hpt : pt ∈ Set.Icc a b := (Set.projIcc a b hab t).2
    have hproj : |ps - pt| ≤ |s - t| := by
      have hraw := (LipschitzWith.projIcc hab).dist_le_mul s t
      have hsimpa := hraw; simp only [NNReal.coe_one, one_mul, Real.dist_eq, ps, pt] at hsimpa ⊢;
      exact hsimpa
    have hbase := hholder ps hps pt hpt
    have hpow : |ps - pt| ^ theta ≤ |s - t| ^ theta :=
      Real.rpow_le_rpow (abs_nonneg _) hproj htheta.le
    calc
      ‖wholeLineRealL2PositiveWindowTrajectory hab g s -
          wholeLineRealL2PositiveWindowTrajectory hab g t‖ =
        ‖wholeLineRealL2PositiveWindowTrajectory hab g ps -
          wholeLineRealL2PositiveWindowTrajectory hab g pt‖ := by
            simp only [wholeLineRealL2PositiveWindowTrajectory, ps, pt,
              Set.projIcc_of_mem hab hps, Set.projIcc_of_mem hab hpt]
      _ ≤ H * |ps - pt| ^ theta := hbase
      _ ≤ H * |s - t| ^ theta := mul_le_mul_of_nonneg_left hpow hH
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The expanded forcing at one time depends only on the two spatial slices
at that time.  This is the bridge used after clamping a compact time window. -/
theorem weightedGeneratorForcingExpandedTrajectory_congr_slice
    (p : CMParams) (eta q : ℝ)
    {u₁ u₂ v₁ v₂ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hu : u₁ q = u₂ q) (hv : v₁ q = v₂ q) :
    weightedGeneratorForcingExpandedTrajectory p eta u₁ v₁ U
        (weightedPopulation eta u₁ U)
        (weightedPopulationX eta u₁ U)
        (weightedSignal eta v₁ V)
        (weightedSignalX eta v₁ V) q =
      weightedGeneratorForcingExpandedTrajectory p eta u₂ v₂ U
        (weightedPopulation eta u₂ U)
        (weightedPopulationX eta u₂ U)
        (weightedSignal eta v₂ V)
        (weightedSignalX eta v₂ V) q := by
  funext x
  simp only [weightedGeneratorForcingExpandedTrajectory,
    weightedFluxDerivativeExpandedTrajectory,
    weightedFluxDerivativeExpanded,
    weightedReactionExpandedTrajectory,
    fluxB1, fluxB2, correctedChemZeroCoefficient, meanA,
    weightedPopulation, weightedPopulationX,
    weightedSignal, weightedSignalX, hu, hv]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) {M T eta c a b Hu Blog : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {K₁ K₂ K₃ K₄ KR EW EWx HW HWx : ℝ}
    {W X : ℝ → WholeLineRealL2}
    (hab : a ≤ b) (hdiam : b - a ≤ 1)
    (ha : 0 < a) (hbT : b < T)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v q))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huC : ∀ q ∈ Set.Icc a b, IsCUnifBdd (coMovingPath c u q))
    (hUC : IsCUnifBdd U)
    (huM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hvEq : ∀ q ∈ Set.Icc a b,
      coMovingPath c v q = frozenElliptic p (coMovingPath c u q))
    (hVEq : V = frozenElliptic p U)
    (hHu : 0 ≤ Hu)
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |coMovingPath c u s x - coMovingPath c u t x| ≤
        Hu * |s - t| ^ (1 / 2 : ℝ))
    (hBlog : 0 ≤ Blog)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hKR : 0 ≤ KR)
    (hB₁_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤ K₁)
    (hB₂_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q x| ≤ K₂)
    (hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃)
    (hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄)
    (hR_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |1 - meanA (1 + p.α) (coMovingPath c u) U q x| ≤ KR)
    (hB₁_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fluxB1 p (coMovingPath c u) (coMovingPath c v) q) volume)
    (hB₂_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q) volume)
    (hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hR_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) (coMovingPath c u) U q x) volume)
    (hF_sq_phys : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) volume)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hWrep : ∀ q ∈ Set.Icc a b,
      (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulation eta (coMovingPath c u) U q))
    (hXrep : ∀ q ∈ Set.Icc a b,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hWnorm : ∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW)
    (hXnorm : ∀ q ∈ Set.Icc a b, ‖X q‖ ≤ EWx)
    (hWmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖W s - W t‖ ≤ HW * |s - t| ^ forcingTimeExponent p)
    (hXmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖X s - X t‖ ≤ HWx * |s - t| ^ forcingTimeExponent p) :
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab s -
            weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab t‖ ≤
          H * |s - t| ^ forcingTimeExponent p) ∧
      Continuous
        (weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
          p eta c u v U V hab) ∧
      ∀ q ∈ Set.Icc a b,
        (((weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q) := by
  let uc : ℝ → ℝ → ℝ :=
    positiveWindowClamp hab (coMovingPath c u)
  let vc : ℝ → ℝ → ℝ :=
    positiveWindowClamp hab (coMovingPath c v)
  have hproj : ∀ q : ℝ,
      (Set.projIcc a b hab q : ℝ) ∈ Set.Icc a b :=
    fun q => (Set.projIcc a b hab q).2
  have huc_eq : ∀ q ∈ Set.Icc a b, uc q = coMovingPath c u q := by
    intro q hq
    dsimp only [uc, positiveWindowClamp]
    simpa using congrArg (fun z : Set.Icc a b => coMovingPath c u z.1)
      (Set.projIcc_of_mem hab hq)
  have hvc_eq : ∀ q ∈ Set.Icc a b, vc q = coMovingPath c v q := by
    intro q hq
    dsimp only [vc, positiveWindowClamp]
    simpa using congrArg (fun z : Set.Icc a b => coMovingPath c v z.1)
      (Set.projIcc_of_mem hab hq)
  have hucC : ∀ q, IsCUnifBdd (uc q) :=
    fun q => huC _ (hproj q)
  have hucM : ∀ q x, uc q x ∈ Set.Icc (0 : ℝ) M :=
    fun q x => huM _ (hproj q) x
  have hvcEq : ∀ q, vc q = frozenElliptic p (uc q) :=
    fun q => hvEq _ (hproj q)
  have huc2 : ∀ q, ContDiff ℝ 2 (uc q) :=
    fun q => hu2 _ (hproj q)
  have hvc2 : ∀ q, ContDiff ℝ 2 (vc q) :=
    fun q => hv2 _ (hproj q)
  have hucHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |uc s x - uc t x| ≤ Hu * |s - t| ^ (1 / 2 : ℝ) := by
    intro s hs t ht x
    rw [huc_eq s hs, huc_eq t ht]
    exact huHolder s hs t ht x
  have hW_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulation eta uc U q) volume := by
    intro q
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        ((huc2 q).continuous.sub hU2.continuous)).aestronglyMeasurable
  have hWx_meas : ∀ q, AEStronglyMeasurable
      (weightedPopulationX eta uc U q) volume := by
    intro q
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hux : Continuous (deriv (uc q)) :=
      (huc2 q).continuous_deriv (by norm_num)
    have hUx : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
    exact ((continuous_const.mul
        (hexp.mul ((huc2 q).continuous.sub hU2.continuous))).add
      (hexp.mul (hux.sub hUx))).aestronglyMeasurable
  have hZ_meas : ∀ q, AEStronglyMeasurable
      (weightedSignal eta vc V q) volume := by
    intro q
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        ((hvc2 q).continuous.sub hV2.continuous)).aestronglyMeasurable
  have hZx_meas : ∀ q, AEStronglyMeasurable
      (weightedSignalX eta vc V q) volume := by
    intro q
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hvx : Continuous (deriv (vc q)) :=
      (hvc2 q).continuous_deriv (by norm_num)
    have hVx : Continuous (deriv V) := hV2.continuous_deriv (by norm_num)
    exact ((continuous_const.mul
        (hexp.mul ((hvc2 q).continuous.sub hV2.continuous))).add
      (hexp.mul (hvx.sub hVx))).aestronglyMeasurable
  have hW_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedPopulation eta uc U q x ^ 2) volume := by
    intro q hq
    simpa only [weightedPopulation, huc_eq q hq] using
      integrable_sq_of_wholeLineRealL2_ae_eq (W q) (hWrep q hq)
  have hWx_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedPopulationX eta uc U q x ^ 2) volume := by
    intro q hq
    simpa only [weightedPopulationX, weightedPopulation,
      huc_eq q hq] using
      integrable_sq_of_wholeLineRealL2_ae_eq (X q) (hXrep q hq)
  have hWrep_c : ∀ q ∈ Set.Icc a b,
      (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulation eta uc U q) := by
    intro q hq
    refine (hWrep q hq).trans (Eventually.of_forall fun x => ?_)
    unfold weightedPopulation
    rw [huc_eq q hq]
  have hXrep_c : ∀ q ∈ Set.Icc a b,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta uc U q) := by
    intro q hq
    refine (hXrep q hq).trans (Eventually.of_forall fun x => ?_)
    unfold weightedPopulationX weightedPopulation
    rw [huc_eq q hq]
  have hW_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Integrable (fun x =>
        (weightedPopulation eta uc U s x -
          weightedPopulation eta uc U t x) ^ 2) volume := by
    intro s hs t ht
    exact integrable_sq_sub_of_integrable_sq
      (hW_meas s) (hW_meas t) (hW_sq s hs) (hW_sq t ht)
  have hWx_diff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Integrable (fun x =>
        (weightedPopulationX eta uc U s x -
          weightedPopulationX eta uc U t x) ^ 2) volume := by
    intro s hs t ht
    exact integrable_sq_sub_of_integrable_sq
      (hWx_meas s) (hWx_meas t) (hWx_sq s hs) (hWx_sq t ht)
  have hW_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedPopulation eta uc U q x ^ 2) ≤ EW ^ 2 := by
    intro q hq
    rw [← wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq (W q) (hWrep_c q hq)]
    nlinarith [hWnorm q hq, norm_nonneg (W q)]
  have hWx_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedPopulationX eta uc U q x ^ 2) ≤ EWx ^ 2 := by
    intro q hq
    rw [← wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq (X q) (hXrep_c q hq)]
    nlinarith [hXnorm q hq, norm_nonneg (X q)]
  have hW_diff_bound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (∫ x : ℝ, (weightedPopulation eta uc U s x -
        weightedPopulation eta uc U t x) ^ 2) ≤
        HW ^ 2 * (|s - t| ^ forcingTimeExponent p) ^ 2 := by
    intro s hs t ht
    have hraw := wholeLineIntegral_sub_sq_le_of_norm_sub_le
      (W s) (W t)
      (hWrep_c s hs) (hWrep_c t ht)
      (mul_nonneg hHW (Real.rpow_nonneg (abs_nonneg _) _)) (hWmod s hs t ht)
    simpa only [mul_pow] using hraw
  have hWx_diff_bound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (∫ x : ℝ, (weightedPopulationX eta uc U s x -
        weightedPopulationX eta uc U t x) ^ 2) ≤
        HWx ^ 2 * (|s - t| ^ forcingTimeExponent p) ^ 2 := by
    intro s hs t ht
    have hraw := wholeLineIntegral_sub_sq_le_of_norm_sub_le
      (X s) (X t)
      (hXrep_c s hs) (hXrep_c t ht)
      (mul_nonneg hHWx (Real.rpow_nonneg (abs_nonneg _) _))
      (hXmod s hs t ht)
    simpa only [mul_pow] using hraw
  let RV := weightedResolverVFactor p M eta
  let RVx := weightedResolverVxFactor p M eta
  let EZ := Real.sqrt RV * EW
  let EZx := Real.sqrt RVx * EW
  have hRV : 0 ≤ RV := by
    unfold RV weightedResolverVFactor
    exact div_nonneg
      (mul_nonneg (sq_nonneg p.γ)
        (Real.rpow_nonneg (zero_le_one.trans hM) _))
      (sq_nonneg (1 - eta))
  have hetaSq : eta ^ 2 < 1 := by
    have hp : 0 < (1 - eta) * (1 + eta) :=
      mul_pos (sub_pos.mpr heta1) (by linarith)
    nlinarith
  have hRVx : 0 ≤ RVx := by
    unfold RVx weightedResolverVxFactor
    exact div_nonneg
      (mul_nonneg (sq_nonneg p.γ)
        (Real.rpow_nonneg (zero_le_one.trans hM) _))
      (sub_nonneg.mpr hetaSq.le)
  have hEZ : 0 ≤ EZ := mul_nonneg (Real.sqrt_nonneg _) hEW
  have hEZx : 0 ≤ EZx := mul_nonneg (Real.sqrt_nonneg _) hEW
  have hsignal : ∀ q ∈ Set.Icc a b,
      Integrable (fun x => weightedSignal eta vc V q x ^ 2) volume ∧
      Integrable (fun x => weightedSignalX eta vc V q x ^ 2) volume ∧
      (∫ x : ℝ, weightedSignal eta vc V q x ^ 2) ≤
        RV * (∫ x : ℝ, weightedPopulation eta uc U q x ^ 2) ∧
      (∫ x : ℝ, weightedSignalX eta vc V q x ^ 2) ≤
        RVx * (∫ x : ℝ, weightedPopulation eta uc U q x ^ 2) := by
    intro q hq
    have hcoU : coMovingPath 0 uc q = uc q := by
      funext x
      simp [coMovingPath]
    have hcoV : coMovingPath 0 vc q = vc q := by
      funext x
      simp [coMovingPath]
    have hclose : Integrable (fun x =>
        Real.exp (2 * eta * x) * |uc q x - U x| ^ 2) volume := by
      refine (hW_sq q hq).congr (Eventually.of_forall fun x => ?_)
      change (Real.exp (eta * x) * (uc q x - U x)) ^ 2 =
        Real.exp (2 * eta * x) * |uc q x - U x| ^ 2
      rw [mul_pow, sq_abs]
      congr 1
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hclose_co : Integrable (fun x =>
        Real.exp (2 * eta * x) *
          |coMovingPath 0 uc q x - U x| ^ 2) volume := by
      simpa only [hcoU] using hclose
    simpa only [weightedSignal, weightedSignalX,
      weightedPopulation, hcoU, hcoV, RV, RVx] using
      weightedSignal_resolver_data p (c := 0) (t := q)
        (u := uc) (v := vc) (U := U) (V := V)
        hM heta heta1 (by simpa only [hcoU] using hucC q) hUC
        (by simpa only [hcoU] using hucM q) hUM
        (by simpa only [hcoU, hcoV] using hvcEq q)
        hVEq
        (by simpa only [hcoV] using
          (hvc2 q).differentiable (by norm_num))
        (hV2.differentiable (by norm_num)) hclose_co
  have hZ_sq := fun q hq => (hsignal q hq).1
  have hZx_sq := fun q hq => (hsignal q hq).2.1
  have hZ_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedSignal eta vc V q x ^ 2) ≤ EZ ^ 2 := by
    intro q hq
    calc
      (∫ x : ℝ, weightedSignal eta vc V q x ^ 2) ≤
          RV * (∫ x : ℝ,
            weightedPopulation eta uc U q x ^ 2) :=
        (hsignal q hq).2.2.1
      _ ≤ RV * EW ^ 2 := mul_le_mul_of_nonneg_left (hW_bound q hq) hRV
      _ = EZ ^ 2 := by
        dsimp only [EZ]
        rw [mul_pow, Real.sq_sqrt hRV]
  have hZx_bound : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, weightedSignalX eta vc V q x ^ 2) ≤ EZx ^ 2 := by
    intro q hq
    calc
      (∫ x : ℝ, weightedSignalX eta vc V q x ^ 2) ≤
          RVx * (∫ x : ℝ,
            weightedPopulation eta uc U q x ^ 2) :=
        (hsignal q hq).2.2.2
      _ ≤ RVx * EW ^ 2 := mul_le_mul_of_nonneg_left (hW_bound q hq) hRVx
      _ = EZx ^ 2 := by
        dsimp only [EZx]
        rw [mul_pow, Real.sq_sqrt hRVx]
  have hB₁_meas_c : ∀ q, AEStronglyMeasurable (fluxB1 p uc vc q) volume := by
    intro q
    have hq := hproj q
    exact hB₁_meas (Set.projIcc a b hab q).1 hq
  have hB₂_meas_c : ∀ q, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta uc vc U q) volume := by
    intro q
    have hq := hproj q
    exact hB₂_meas (Set.projIcc a b hab q).1 hq
  have hR_meas_c : ∀ q, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) uc U q x) volume := by
    intro q
    have hq := hproj q
    simpa only [uc, positiveWindowClamp, meanA] using
      hR_meas (Set.projIcc a b hab q).1 hq
  have hF_meas_phys : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q) volume := by
    intro q hq
    exact weightedGeneratorForcing_aestronglyMeasurable_of_classical_slices
      p (eta := eta) hsol (ha.trans_le hq.1) (hq.2.trans_lt hbT) hTW
        (hu2 q hq) (hv2 q hq) hU2 hV2
  have hExpandedEq : ∀ q ∈ Set.Icc a b,
      weightedGeneratorForcingExpandedTrajectory p eta uc vc U
          (weightedPopulation eta uc U)
          (weightedPopulationX eta uc U)
          (weightedSignal eta vc V)
          (weightedSignalX eta vc V) q =
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q := by
    intro q hq
    exact (weightedGeneratorForcingExpandedTrajectory_congr_slice
      p eta q (huc_eq q hq) (hvc_eq q hq)).trans
        (weightedGeneratorForcingExpandedTrajectory_fun_eq_generatorForcing
          p hsol (ha.trans_le hq.1) (hq.2.trans_lt hbT) hTW
            (fun x => (huM q hq x).1) ((hu2 q hq).of_le (by norm_num))
            (hv2 q hq) (hU2.of_le (by norm_num)) hV2)
  have hF_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedGeneratorForcingExpandedTrajectory p eta uc vc U
        (weightedPopulation eta uc U)
        (weightedPopulationX eta uc U)
        (weightedSignal eta vc V)
        (weightedSignalX eta vc V) q) volume := by
    intro q hq
    exact (hF_meas_phys q hq).congr
      (Eventually.of_forall fun x => congrFun (hExpandedEq q hq).symm x)
  have hF_sq : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcingExpandedTrajectory p eta uc vc U
        (weightedPopulation eta uc U)
        (weightedPopulationX eta uc U)
        (weightedSignal eta vc V)
        (weightedSignalX eta vc V) q x ^ 2) volume := by
    intro q hq
    exact (hF_sq_phys q hq).congr
      (Eventually.of_forall fun x =>
        (congrArg (fun z : ℝ => z ^ 2) (congrFun (hExpandedEq q hq) x)).symm)
  have hB₁_bound_c : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p uc vc q x| ≤ K₁ := by
    intro q hq x
    have huq := huc_eq q hq
    have hvq := hvc_eq q hq
    simpa only [fluxB1, huq, hvq] using hB₁_bound q hq x
  have hB₂_bound_c : ∀ q ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta uc vc U q x| ≤ K₂ := by
    intro q hq x
    have huq := huc_eq q hq
    have hvq := hvc_eq q hq
    simpa only [weightedFluxPopulationCoefficient, fluxB1, fluxB2,
      correctedChemZeroCoefficient, meanA, huq, hvq] using
      hB₂_bound q hq x
  have hR_bound_c : ∀ q ∈ Set.Icc a b, ∀ x,
      |1 - meanA (1 + p.α) uc U q x| ≤ KR := by
    intro q hq x
    have huq := huc_eq q hq
    simpa only [meanA, huq] using hR_bound q hq x
  have hExpandedHolder :=
    exists_weightedGeneratorForcingExpandedPositiveWindowL2Trajectory_natural_uniform_holder
      p hab hdiam hM heta heta1 hucC hucM hUM hUpos
        hBlog hlog hvcEq
        (fun q => (hvc2 q).differentiable (by norm_num))
        hHu hucHolder hK₁ hK₂ hK₃ hK₄ hKR hEW hEWx hEZ hEZx
        hHW hHWx hB₁_bound_c hB₂_bound_c hB₃_bound hB₄_bound hR_bound_c
        hB₁_meas_c hB₂_meas_c hB₃_meas hB₄_meas hR_meas_c
        hW_meas hWx_meas hZ_meas hZx_meas hF_meas hF_sq
        hW_diff hWx_diff hW_sq hWx_sq hZ_sq hZx_sq
        hW_diff_bound hWx_diff_bound hW_bound hWx_bound hZ_bound hZx_bound
  have hClampTrajectoryEq :
      wholeLineRealL2PositiveWindowTrajectory hab
          (weightedGeneratorForcingExpandedTrajectory p eta uc vc U
            (weightedPopulation eta uc U)
            (weightedPopulationX eta uc U)
            (weightedSignal eta vc V)
            (weightedSignalX eta vc V)) =
        wholeLineRealL2PositiveWindowTrajectory hab
          (weightedGeneratorForcingExpandedTrajectory p eta
            (coMovingPath c u) (coMovingPath c v) U
            (weightedPopulation eta (coMovingPath c u) U)
            (weightedPopulationX eta (coMovingPath c u) U)
            (weightedSignal eta (coMovingPath c v) V)
            (weightedSignalX eta (coMovingPath c v) V)) := by
    apply wholeLineRealL2PositiveWindowTrajectory_congr
    intro q hq
    exact weightedGeneratorForcingExpandedTrajectory_congr_slice
      p eta q (huc_eq q hq) (hvc_eq q hq)
  have hExpandedHolderPhysical : ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖wholeLineRealL2PositiveWindowTrajectory hab
            (weightedGeneratorForcingExpandedTrajectory p eta
              (coMovingPath c u) (coMovingPath c v) U
              (weightedPopulation eta (coMovingPath c u) U)
              (weightedPopulationX eta (coMovingPath c u) U)
              (weightedSignal eta (coMovingPath c v) V)
              (weightedSignalX eta (coMovingPath c v) V)) s -
          wholeLineRealL2PositiveWindowTrajectory hab
            (weightedGeneratorForcingExpandedTrajectory p eta
              (coMovingPath c u) (coMovingPath c v) U
              (weightedPopulation eta (coMovingPath c u) U)
              (weightedPopulationX eta (coMovingPath c u) U)
              (weightedSignal eta (coMovingPath c v) V)
              (weightedSignalX eta (coMovingPath c v) V)) t‖ ≤
        H * |s - t| ^ forcingTimeExponent p := by
    rw [← hClampTrajectoryEq]
    exact hExpandedHolder
  obtain ⟨H, hH, hholder⟩ :=
    exists_weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_holder_of_expanded
      p hab ha hbT hsol hTW (fun q hq x => (huM q hq x).1)
        hu2 hv2 hU2 hV2 hExpandedHolderPhysical
  refine ⟨H, hH, hholder,
    wholeLineRealL2PositiveWindowTrajectory_continuous_of_holder
      hab (forcingTimeExponent_pos p) hH hholder, ?_⟩
  intro q hq
  exact weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_coe_ae
    p eta c u v U V hab hF_meas_phys hF_sq_phys hq
