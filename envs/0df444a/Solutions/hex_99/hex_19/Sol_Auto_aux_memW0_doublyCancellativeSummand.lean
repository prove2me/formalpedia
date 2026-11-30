-- Prove2me | solution 1 for Auto.aux_memW0_doublyCancellativeSummand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:03:02.109303+00:00
-- url     : https://prove2.me/submissions/800f9098-0818-4214-85ac-e2bc8b3a0268

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_f7.hex_3f.Thm_Auto_aux_memW0_singlyCancellativeSummand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun u : RealVector k × ℝ => ∫ r : ℝ, ∫ s : ℝ,
      rho (u.1, u.2 - r - s) * phi r * phi s) := by
  let psi : KKernel k := fun v => ∫ s : ℝ, rho (v.1, v.2 - s) * phi s
  have hpsi : MemW0 psi :=
    aux_memW0_singlyCancellativeSummand k rho hrho phi hphi
  have houter : MemW0 (fun u : RealVector k × ℝ =>
      ∫ r : ℝ, psi (u.1, u.2 - r) * phi r) :=
    aux_memW0_singlyCancellativeSummand k psi hpsi phi hphi
  have hEq :
      (fun u : RealVector k × ℝ => ∫ r : ℝ, psi (u.1, u.2 - r) * phi r) =
        fun u : RealVector k × ℝ => ∫ r : ℝ, ∫ s : ℝ,
          rho (u.1, u.2 - r - s) * phi r * phi s := by
    funext u
    apply integral_congr_ae
    filter_upwards [] with r
    change (∫ s : ℝ, rho (u.1, u.2 - r - s) * phi s) * phi r =
      ∫ s : ℝ, rho (u.1, u.2 - r - s) * phi r * phi s
    calc
      (∫ s : ℝ, rho (u.1, u.2 - r - s) * phi s) * phi r =
          ∫ s : ℝ, (rho (u.1, u.2 - r - s) * phi s) * phi r :=
        (integral_mul_const (phi r) _).symm
      _ = ∫ s : ℝ, rho (u.1, u.2 - r - s) * phi r * phi s := by
        apply integral_congr_ae
        filter_upwards [] with s
        ring
  rw [← hEq]
  exact houter
end Auto
