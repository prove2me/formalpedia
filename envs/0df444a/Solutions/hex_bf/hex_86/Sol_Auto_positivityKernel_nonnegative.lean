-- Prove2me | solution 1 for Auto.positivityKernel_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:12.051118+00:00
-- url     : https://prove2.me/submissions/47076dca-ac67-4670-9084-4b504d7b13e9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_84.hex_e2.Thm_Auto_aux_positivityKernel_prismForm_exists_coordinatePerm
public import Theorems.hex_83.hex_f3.Thm_Auto_aux_positivityKernel_last_nonnegative

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (hrho_nonneg : ∀ u, 0 ≤ rho u)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (_hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismBrascampLiebForm n (k + 1) (by omega) hkn
      (positivityKernel k rho phi i) (fun j x => F j x) := by
  obtain ⟨Fpre, hconj⟩ :=
    aux_positivityKernel_prismForm_exists_coordinatePerm n k hk hkn rho phi i F
  rw [hconj]
  exact aux_positivityKernel_last_nonnegative n k hk hkn rho hrho hrho_nonneg phi hphi Fpre
end Auto
