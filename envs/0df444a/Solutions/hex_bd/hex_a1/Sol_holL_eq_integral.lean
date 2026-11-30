-- Prove2me | solution 1 for holL_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:48.515165+00:00
-- url     : https://prove2.me/submissions/79bf5501-113e-47c8-b023-70e38c310839

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_37.hex_62.Thm_conj_projE0_eq_rankOne
public import Theorems.hex_ca.hex_dd.Thm_continuousOn_holA_integrand
public import Theorems.hex_d9.hex_ff.Thm_holL_eq


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    holL G k r = ((k ^ 2 / 2 : ℝ) : ℂ) •
      ∫ θ in (0 : ℝ)..(2 * π), ((jac G r θ : ℝ) : ℂ) • rankOne (holVec G k r θ) := by
  set M := holH G k r * star (holR G k r) with hM
  let Φ : (L2N →L[ℂ] L2N) →L[ℝ] (L2N →L[ℂ] L2N) :=
    ((((ContinuousLinearMap.mul ℂ (L2N →L[ℂ] L2N)).flip (star M)).comp
      (ContinuousLinearMap.mul ℂ (L2N →L[ℂ] L2N) M))).restrictScalars ℝ
  have hΦ : ∀ X, Φ X = M * X * star M := fun X => rfl
  have hint : IntervalIntegrable (fun θ => ((jac G r θ : ℝ) : ℂ) •
      (star (holW G k r θ) * projE0 * holW G k r θ)) volume 0 (2 * π) :=
    (continuousOn_holA_integrand k hG hr).intervalIntegrable_of_Icc two_pi_pos.le
  rw [holL_eq, ← hM, holA, ← hΦ, ← Φ.intervalIntegral_comp_comm hint]
  congr 2
  funext θ
  rw [hΦ, mul_smul_comm, smul_mul_assoc, conj_projE0_eq_rankOne]
  rfl
