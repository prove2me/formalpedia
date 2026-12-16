-- Prove2me | solution 1 for Chemotaxis.Paper1.capWeight_fourProfile_resolver_commutator_of_source_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:58:42.338934+00:00
-- url     : https://prove2.me/submissions/fbf2ae3e-e7f0-4d20-8977-c27f353173c9

import Definitions.hex_c2.hex_45.Def_Chemotaxis_Paper1_WaveFrozenEllipticDep
import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Definitions.hex_63.hex_58.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileResolver
import Mathlib
import Theorems.hex_cb.hex_83.Thm_Chemotaxis_Paper1_weighted_resolver_gradient_of_ratio_bound
import Theorems.hex_d1.hex_62.Thm_Chemotaxis_Paper1_weighted_resolver_value_of_ratio_bound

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
end
end Chemotaxis.PDE
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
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
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Signed derivative-kernel representation for the frozen Green resolver. -/
theorem Psi_deriv_eq_frozenEllipticDerivKernel
    {s : ℝ → ℝ} (hs : IsCUnifBdd s) (x : ℝ) :
    deriv (Psi s 1 1) x =
      1 / 2 * ∫ y, frozenEllipticDerivKernel x y * s y := by
  have hfun :
      Psi s 1 1 = fun z =>
        1 / 2 * ∫ y, Real.exp (-(1 : ℝ) * |z - y|) * s y := by
    funext z
    unfold Psi
    simp only [Real.sqrt_one, mul_one]
  have hLeib := hasDerivAt_integral_exp_neg_mul_abs_sub_general
    (a := 1) one_pos hs x
  have hda := hLeib.const_mul (1 / 2)
  rw [hfun, hda.deriv]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold frozenEllipticDerivKernel
  by_cases hyx : y ≤ x
  · simp only [hyx, if_true]
    ring_nf
  · simp only [hyx, if_false]
    ring_nf
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
/-- The square-root cap ratio is bounded by `exp (eta * |x-y|)`, uniformly
in the cap radius `R`. -/
theorem capWeightSqrtRatio_le_exp_abs
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeightSqrtRatio eta R x y ≤ Real.exp (eta * |x - y|) := by
  unfold capWeightSqrtRatio
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hcap := capWeight_le_exp_abs_mul heta R x y
    rw [div_le_iff₀ (capWeight_pos eta R y)]
    calc
      capWeight eta R x ≤
          Real.exp (2 * eta * |x - y|) * capWeight eta R y := hcap
      _ = Real.exp (eta * |x - y|) ^ 2 * capWeight eta R y := by
        rw [pow_two, ← Real.exp_add]
        congr 2
        ring
/-- Multiplicative form of the square-root ratio estimate, matching the
resolver API. -/
theorem capWeightSqrt_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeightSqrt eta R x ≤
      Real.exp (eta * |x - y|) * capWeightSqrt eta R y := by
  have hratio := capWeightSqrtRatio_le_exp_abs heta R x y
  have hratio_eq : capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y := by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]
  rw [hratio_eq] at hratio
  have hy : capWeightSqrt eta R y ≠ 0 :=
    ne_of_gt (capWeightSqrt_pos eta R y)
  calc
    capWeightSqrt eta R x =
        (capWeightSqrt eta R x / capWeightSqrt eta R y) *
          capWeightSqrt eta R y := by field_simp
    _ ≤ Real.exp (eta * |x - y|) * capWeightSqrt eta R y :=
      mul_le_mul_of_nonneg_right hratio (capWeightSqrt_pos eta R y).le
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem isCUnifBdd_sub {f g : ℝ → ℝ}
    (hf : IsCUnifBdd f) (hg : IsCUnifBdd g) :
    IsCUnifBdd (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rcases hf.2 with ⟨Bf, hBf⟩
  rcases hg.2 with ⟨Bg, hBg⟩
  exact ⟨Bf + Bg, fun x => le_trans (abs_sub _ _) (add_le_add (hBf x) (hBg x))⟩
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    (p : CMParams) {M eta R B : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    {u₂ u₁ v₂ v₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hv₂ : IsCUnifBdd v₂) (hv₁ : IsCUnifBdd v₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hv₂_mem : ∀ x, v₂ x ∈ Set.Icc (0 : ℝ) M)
    (hv₁_mem : ∀ x, v₁ x ∈ Set.Icc (0 : ℝ) M)
    (hsource : Integrable (fun x => capWeight eta R x *
      |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2))
    (hsourceBound :
      (∫ x : ℝ, capWeight eta R x *
        |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2) ≤ B) :
    (Integrable (fun x => capWeight eta R x *
        |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) ≤
          (1 / (1 - eta)) ^ 2 * B) ∧
    (Integrable (fun x => capWeight eta R x *
        |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) ≤
          (1 / (1 - eta)) ^ 2 * B) := by
  let s₂₁ : ℝ → ℝ := fun x => u₂ x ^ p.γ - u₁ x ^ p.γ
  let sᵥ₂₁ : ℝ → ℝ := fun x => v₂ x ^ p.γ - v₁ x ^ p.γ
  let s : ℝ → ℝ := fun x => s₂₁ x - sᵥ₂₁ x
  have hs₂₁ : IsCUnifBdd s₂₁ := by
    dsimp [s₂₁]
    exact rpow_difference_isCUnifBdd p.hγ hu₁ hu₂ hu₁_mem hu₂_mem
  have hsᵥ₂₁ : IsCUnifBdd sᵥ₂₁ := by
    dsimp [sᵥ₂₁]
    exact rpow_difference_isCUnifBdd p.hγ hv₁ hv₂ hv₁_mem hv₂_mem
  have hs : IsCUnifBdd s := by
    dsimp [s]
    exact isCUnifBdd_sub hs₂₁ hsᵥ₂₁
  have hsource' : Integrable (fun x =>
      (capWeightSqrt eta R x * s x) ^ 2) := by
    refine hsource.congr (Eventually.of_forall fun x => ?_)
    change capWeight eta R x *
      |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2 =
        (capWeightSqrt eta R x * s x) ^ 2
    rw [capWeightSqrt_mul_sq_eq]
    rfl
  have hsourceBound' :
      (∫ x : ℝ, (capWeightSqrt eta R x * s x) ^ 2) ≤ B := by
    rw [show (∫ x : ℝ, (capWeightSqrt eta R x * s x) ^ 2) =
        ∫ x : ℝ, capWeight eta R x *
          |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2 by
      apply integral_congr_ae
      filter_upwards with x
      rw [capWeightSqrt_mul_sq_eq]
      rfl]
    exact hsourceBound
  have hvalue := weighted_resolver_value_of_ratio_bound
    heta1
    (capWeightSqrt_continuous eta R)
    (capWeightSqrt_pos eta R)
    (capWeightSqrt_le_exp_abs_mul heta0 R)
    hs hsource'
  have hgrad := weighted_resolver_gradient_of_ratio_bound
    heta0 heta1
    (capWeightSqrt_continuous eta R)
    (capWeightSqrt_pos eta R)
    (capWeightSqrt_le_exp_abs_mul heta0 R)
    hs hsource'
  have hpow_u₂ : IsCUnifBdd (fun x => u₂ x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu₂ (fun x => (hu₂_mem x).1)
  have hpow_u₁ : IsCUnifBdd (fun x => u₁ x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu₁ (fun x => (hu₁_mem x).1)
  have hpow_v₂ : IsCUnifBdd (fun x => v₂ x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hv₂ (fun x => (hv₂_mem x).1)
  have hpow_v₁ : IsCUnifBdd (fun x => v₁ x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hv₁ (fun x => (hv₁_mem x).1)
  have hpair_u : ∀ x,
      frozenElliptic p u₂ x - frozenElliptic p u₁ x = Psi s₂₁ 1 1 x := by
    intro x
    dsimp [s₂₁]
    unfold frozenElliptic
    exact (Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow_u₂ x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow_u₁ x))).symm
  have hpair_v : ∀ x,
      frozenElliptic p v₂ x - frozenElliptic p v₁ x = Psi sᵥ₂₁ 1 1 x := by
    intro x
    dsimp [sᵥ₂₁]
    unfold frozenElliptic
    exact (Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow_v₂ x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow_v₁ x))).symm
  have hvalueEq : ∀ x,
      fourProfileResolverValue p u₂ u₁ v₂ v₁ x = Psi s 1 1 x := by
    intro x
    rw [show fourProfileResolverValue p u₂ u₁ v₂ v₁ x =
        (frozenElliptic p u₂ x - frozenElliptic p u₁ x) -
          (frozenElliptic p v₂ x - frozenElliptic p v₁ x) by rfl,
      hpair_u x, hpair_v x]
    exact (Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hs₂₁ x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hsᵥ₂₁ x))).symm
  have hsourceSubFun :
      (fun x => Psi s₂₁ 1 1 x - Psi sᵥ₂₁ 1 1 x) = Psi s 1 1 := by
    funext x
    exact (Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hs₂₁ x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hsᵥ₂₁ x))).symm
  have hgradEq : ∀ x,
      fourProfileResolverGradient p u₂ u₁ v₂ v₁ x = deriv (Psi s 1 1) x := by
    intro x
    have hgrad_u : deriv (frozenElliptic p u₂) x -
        deriv (frozenElliptic p u₁) x = deriv (Psi s₂₁ 1 1) x := by
      rw [frozenElliptic_deriv_diff_eq p hu₂
        (fun y => (hu₂_mem y).1) hu₁ (fun y => (hu₁_mem y).1) x,
        Psi_deriv_eq_frozenEllipticDerivKernel hs₂₁ x]
    have hgrad_v : deriv (frozenElliptic p v₂) x -
        deriv (frozenElliptic p v₁) x = deriv (Psi sᵥ₂₁ 1 1) x := by
      rw [frozenElliptic_deriv_diff_eq p hv₂
        (fun y => (hv₂_mem y).1) hv₁ (fun y => (hv₁_mem y).1) x,
        Psi_deriv_eq_frozenEllipticDerivKernel hsᵥ₂₁ x]
    rw [fourProfileResolverGradient, hgrad_u, hgrad_v, ← hsourceSubFun]
    exact (deriv_sub (Psi_differentiable one_pos one_pos hs₂₁ x)
      (Psi_differentiable one_pos one_pos hsᵥ₂₁ x)).symm
  have hvalueInt : Integrable (fun x => capWeight eta R x *
      |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) := by
    refine hvalue.1.congr (Eventually.of_forall fun x => ?_)
    change (capWeightSqrt eta R x * Psi s 1 1 x) ^ 2 =
      capWeight eta R x *
        |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2
    rw [← hvalueEq x, capWeightSqrt_mul_sq_eq]
  have hgradInt : Integrable (fun x => capWeight eta R x *
      |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) := by
    refine hgrad.1.congr (Eventually.of_forall fun x => ?_)
    change (capWeightSqrt eta R x * deriv (Psi s 1 1) x) ^ 2 =
      capWeight eta R x *
        |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2
    rw [← hgradEq x, capWeightSqrt_mul_sq_eq]
  refine ⟨⟨hvalueInt, ?_⟩, ⟨hgradInt, ?_⟩⟩
  · calc
      (∫ x : ℝ, capWeight eta R x *
          |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) =
          ∫ x : ℝ, (capWeightSqrt eta R x * Psi s 1 1 x) ^ 2 := by
            apply integral_congr_ae
            filter_upwards with x
            rw [hvalueEq x, capWeightSqrt_mul_sq_eq]
      _ ≤ (1 / (1 - eta)) ^ 2 *
          ∫ x : ℝ, (capWeightSqrt eta R x * s x) ^ 2 := hvalue.2
      _ ≤ (1 / (1 - eta)) ^ 2 * B :=
        mul_le_mul_of_nonneg_left hsourceBound' (sq_nonneg _)
  · calc
      (∫ x : ℝ, capWeight eta R x *
          |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) =
          ∫ x : ℝ, (capWeightSqrt eta R x * deriv (Psi s 1 1) x) ^ 2 := by
            apply integral_congr_ae
            filter_upwards with x
            rw [hgradEq x, capWeightSqrt_mul_sq_eq]
      _ ≤ (1 / (1 - eta)) ^ 2 *
          ∫ x : ℝ, (capWeightSqrt eta R x * s x) ^ 2 := hgrad.2
      _ ≤ (1 / (1 - eta)) ^ 2 * B :=
        mul_le_mul_of_nonneg_left hsourceBound' (sq_nonneg _)
