-- Prove2me | solution 1 for CVQKD.Discrete.joint_rows
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:49.994478+00:00
-- url     : https://prove2.me/submissions/0ef24486-e235-4e4f-a0f6-f0db003f93e9

import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_df.hex_27.Thm_CVQKD_Discrete_hs_flip
import Theorems.hex_6e.hex_ed.Thm_CVQKD_Discrete_joint_zero
import Theorems.hex_0f.hex_40.Thm_CVQKD_Discrete_ratio_power
import Theorems.hex_7d.hex_27.Thm_CVQKD_Discrete_row_residual
import Theorems.hex_96.hex_27.Thm_CVQKD_Discrete_spectral_norm

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

/-- Keep the joint weights, including coherences between the two bases. -/
private theorem row_power {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A)
    (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H)
    (he : ∀ j, operator ρ (e j) = (q j:ℂ) • e j)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ)
    (u : H) {s : ℝ} (hs : 0 < s) (hu : S u = (s:ℂ) • u)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    ENNReal.ofReal (‖adjoint (jointAmplitude hS A - A) u‖^2) ≤
      ∑' j, ENNReal.ofReal ((q j / s)^x * (q j * ‖inner ℂ (e j) u‖^2)) := by
  obtain ⟨z,hz,hz'⟩ := row_residual hS A u hs hu
  have hn := spectral_norm A hρ q (fun j => (hq j).le) e ht
  rw [map_sub,jointAmplitude,adjoint_adjoint,sub_apply,norm_sub_rev,hz,hn]
  apply ENNReal.tsum_le_tsum
  intro j
  have hc : A (adjoint A (e j)) = (q j:ℂ) • e j := by rw [← comp_apply,← hρ,he]
  rw [hz' (e j) (q j) (hq j).le hc,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← ENNReal.ofReal_mul (hq j).le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (ratio_power hs (hq j).le hx hx')
    (mul_nonneg (hq j).le (sq_nonneg _))
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem solution {B K : Type*} (d : HilbertBasis K ℂ G) (b : HilbertBasis B ℂ H)
    (k : I → B) (hk : Function.Injective k) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hu : ∀ i, S (b (k i)) = (s i:ℂ) • b (k i))
    (hz : ∀ r, r ∉ Set.range k → S (b r) = 0)
    (hsup : ∀ r, S (b r) = 0 → ∀ v, inner ℂ (b r) (A v) = 0)
    {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A)
    (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H)
    (he : ∀ j, operator ρ (e j) = (q j:ℂ) • e j)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (∑' a, ENNReal.ofReal (‖(jointAmplitude hS A - A) (d a)‖^2)) ≤
      ∑' i, ∑' j, ENNReal.ofReal ((q j / s i)^x *
        (q j * ‖inner ℂ (e j) (b (k i))‖^2)) := by
  let D := jointAmplitude hS A - A
  have hsupp : Function.support (fun r => ENNReal.ofReal (‖adjoint D (b r)‖^2)) ⊆
      Set.range k := by
    intro r hr
    by_contra hn
    have h0 := hz r hn
    have ha : adjoint A (b r) = 0 := by
      apply ext_inner_right ℂ
      intro v
      rw [adjoint_inner_left,inner_zero_left]
      exact hsup r h0 v
    exact hr (by simp [D,jointAmplitude,joint_zero hS A (b r) h0,ha])
  rw [hs_flip b d,← hk.tsum_eq hsupp]
  exact ENNReal.tsum_le_tsum fun i => row_power hS A hρ q hq e he ht
    (b (k i)) (hs i) (hu i) hx hx'
