-- Prove2me | solution 1 for Auto.cauchySchwarzLift_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:49:14.910921+00:00
-- url     : https://prove2.me/submissions/e37581a9-b856-4014-bf70-155fcedccfbb

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_57.hex_38.Thm_Auto_aux_memW0_cauchySchwarzLiftSummand
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k J : ℕ) (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (cauchySchwarzLift rho phi) := by
  unfold cauchySchwarzLift
  apply aux_memW0_finset_sum Finset.univ
  intro j _
  exact aux_memW0_cauchySchwarzLiftSummand k (rho j) (hrho j) (phi j) (hphi j)
end Auto
