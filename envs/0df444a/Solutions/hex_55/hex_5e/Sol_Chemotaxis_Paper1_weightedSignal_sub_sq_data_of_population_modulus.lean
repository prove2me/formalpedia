-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedSignal_sub_sq_data_of_population_modulus
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:47:18.293678+00:00
-- url     : https://prove2.me/submissions/d1a6db82-ae78-4c5f-b05d-d74bcaad29ab

import Definitions.hex_e3.hex_4e.Def_Chemotaxis_Paper1_Lemma53Full
import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Mathlib
import Theorems.hex_4b.hex_e2.Thm_Chemotaxis_Paper1_Lemma_5_3_holds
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
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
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

open Chemotaxis.Paper1
open Filter MeasureTheory Topology
open Chemotaxis

theorem solution
    (p : CMParams) {M eta s t HW rho : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (hvDiff : ∀ q, Differentiable ℝ (v q))
    (hHW : 0 ≤ HW) (hrho : 0 ≤ rho)
    (hW_diff : Integrable (fun x =>
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) volume)
    (hW_diff_bound : (∫ x : ℝ,
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) ≤ HW ^ 2 * rho ^ 2) :
    Integrable (fun x =>
      (weightedSignal eta v V s x -
        weightedSignal eta v V t x) ^ 2) volume ∧
      Integrable (fun x =>
        (weightedSignalX eta v V s x -
          weightedSignalX eta v V t x) ^ 2) volume ∧
      (∫ x : ℝ,
        (weightedSignal eta v V s x -
          weightedSignal eta v V t x) ^ 2) ≤
        weightedResolverVFactor p M eta * HW ^ 2 * rho ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX eta v V s x -
          weightedSignalX eta v V t x) ^ 2) ≤
        weightedResolverVxFactor p M eta * HW ^ 2 * rho ^ 2 := by
  have _ := hHW
  have _ := hrho
  have hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u s x - u t x| ^ 2) volume := by
    refine hW_diff.congr (Eventually.of_forall fun x => ?_)
    unfold weightedPopulation
    change
      (Real.exp (eta * x) * (u s x - U x) -
          Real.exp (eta * x) * (u t x - U x)) ^ 2 =
        Real.exp (2 * eta * x) * |u s x - u t x| ^ 2
    rw [show
        (Real.exp (eta * x) * (u s x - U x) -
            Real.exp (eta * x) * (u t x - U x)) =
          Real.exp (eta * x) * (u s x - u t x) by ring,
      mul_pow, sq_abs]
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hcoU : coMovingPath 0 u s = u s := by
    funext x
    simp [coMovingPath]
  have hcoV : coMovingPath 0 v s = v s := by
    funext x
    simp [coMovingPath]
  have hclose_co : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath 0 u s x - u t x| ^ 2) volume := by
    simpa only [hcoU] using hclose
  have hraw := weightedSignal_resolver_data
    p (c := 0) (t := s) (u := u) (v := v) (U := u t) (V := v t)
      hM heta heta1
      (by simpa only [hcoU] using huC s) (huC t)
      (by simpa only [hcoU] using huM s) (huM t)
      (by simpa only [hcoU, hcoV] using hvEq s) (hvEq t)
      (by simpa only [hcoV] using hvDiff s) (hvDiff t) hclose_co
  have hWfun :
      weightedPopulation eta (coMovingPath 0 u) (u t) s =
        fun x => weightedPopulation eta u U s x -
          weightedPopulation eta u U t x := by
    funext x
    simp only [weightedPopulation, coMovingPath, zero_mul, add_zero]
    ring
  have hZfun :
      weightedSignal eta (coMovingPath 0 v) (v t) s =
        fun x => weightedSignal eta v V s x -
          weightedSignal eta v V t x := by
    funext x
    simp only [weightedSignal, coMovingPath, zero_mul, add_zero]
    ring
  have hZxfun :
      weightedSignalX eta (coMovingPath 0 v) (v t) s =
        fun x => weightedSignalX eta v V s x -
          weightedSignalX eta v V t x := by
    funext x
    simp only [weightedSignalX, weightedSignal,
      coMovingPath, zero_mul, add_zero]
    rw [congrArg (fun f : ℝ → ℝ => deriv f x) hcoV]
    ring
  rw [hWfun, hZfun, hZxfun] at hraw
  have hRV : 0 ≤ weightedResolverVFactor p M eta := by
    unfold weightedResolverVFactor
    exact div_nonneg
      (mul_nonneg (sq_nonneg p.γ)
        (Real.rpow_nonneg (zero_le_one.trans hM) _))
      (sq_nonneg (1 - eta))
  have hetaSq : eta ^ 2 < 1 := by
    have hprod : 0 < (1 - eta) * (1 + eta) :=
      mul_pos (sub_pos.mpr heta1) (by linarith)
    nlinarith
  have hRVx : 0 ≤ weightedResolverVxFactor p M eta := by
    unfold weightedResolverVxFactor
    exact div_nonneg
      (mul_nonneg (sq_nonneg p.γ)
        (Real.rpow_nonneg (zero_le_one.trans hM) _))
      (sub_nonneg.mpr hetaSq.le)
  have hZint : Integrable (fun x =>
      (weightedSignal eta v V s x -
        weightedSignal eta v V t x) ^ 2) volume := by
    exact hraw.1
  have hZxint : Integrable (fun x =>
      (weightedSignalX eta v V s x -
        weightedSignalX eta v V t x) ^ 2) volume := by
    exact hraw.2.1
  have hZbound : (∫ x : ℝ,
      (weightedSignal eta v V s x -
        weightedSignal eta v V t x) ^ 2) ≤
      weightedResolverVFactor p M eta * HW ^ 2 * rho ^ 2 := by
    calc
      (∫ x : ℝ,
          (weightedSignal eta v V s x -
            weightedSignal eta v V t x) ^ 2) ≤
        weightedResolverVFactor p M eta *
          (∫ x : ℝ,
            (weightedPopulation eta u U s x -
              weightedPopulation eta u U t x) ^ 2) := hraw.2.2.1
      _ ≤ weightedResolverVFactor p M eta *
          (HW ^ 2 * rho ^ 2) :=
        mul_le_mul_of_nonneg_left hW_diff_bound hRV
      _ = weightedResolverVFactor p M eta * HW ^ 2 * rho ^ 2 := by ring
  have hZxbound : (∫ x : ℝ,
      (weightedSignalX eta v V s x -
        weightedSignalX eta v V t x) ^ 2) ≤
      weightedResolverVxFactor p M eta * HW ^ 2 * rho ^ 2 := by
    calc
      (∫ x : ℝ,
          (weightedSignalX eta v V s x -
            weightedSignalX eta v V t x) ^ 2) ≤
        weightedResolverVxFactor p M eta *
          (∫ x : ℝ,
            (weightedPopulation eta u U s x -
              weightedPopulation eta u U t x) ^ 2) := hraw.2.2.2
      _ ≤ weightedResolverVxFactor p M eta *
          (HW ^ 2 * rho ^ 2) :=
        mul_le_mul_of_nonneg_left hW_diff_bound hRVx
      _ = weightedResolverVxFactor p M eta * HW ^ 2 * rho ^ 2 := by ring
  exact ⟨hZint, hZxint, hZbound, hZxbound⟩
