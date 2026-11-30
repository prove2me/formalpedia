-- Prove2me | solution 1 for Auto.aux_positivityKernel_last_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:33.65751+00:00
-- url     : https://prove2.me/submissions/340d45ac-6e88-4c3e-8185-e0be32d5f837

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_09.hex_23.Thm_Auto_aux_singlyCancellativeA2_eq_liftPrism
public import Theorems.hex_08.hex_11.Thm_Auto_aux_positivityKernel_last_eq_singlyCancellativeLift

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
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismBrascampLiebForm n (k + 1) (by omega) hkn
      (positivityKernel k rho phi (Fin.last k)) (fun j x => F j x) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
  cases hd
  rw [aux_positivityKernel_last_eq_singlyCancellativeLift k rho hrho_nonneg phi]
  rw [← aux_singlyCancellativeA2_eq_liftPrism k d 1 (by omega) hk
    (fun _ => rho) (fun _ => phi) (fun _ => hrho) (fun _ => hphi) F]
  apply Finset.sum_nonneg
  intro j _
  apply integral_nonneg
  intro p
  exact Real.rpow_nonneg (abs_nonneg _) _
end Auto
