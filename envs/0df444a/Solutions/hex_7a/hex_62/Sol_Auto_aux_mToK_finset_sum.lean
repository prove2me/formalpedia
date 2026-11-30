-- Prove2me | solution 1 for Auto.aux_mToK_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:01:14.39813+00:00
-- url     : https://prove2.me/submissions/9f1d10db-0cde-41c1-aed3-00bb06be4dbb

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_68.hex_ea.Thm_Auto_mToK_integrand_memW0
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hk : 1 ≤ k) (M : Fin J → MKernel k)
    (hM : ∀ j, MemW0 (M j)) :
    mToK k hk (fun y => ∑ j, M j y) = fun z => ∑ j, mToK k hk (M j) z := by
  funext z
  unfold mToK
  rw [integral_finsetSum]
  intro j _
  exact aux_memW0_integrable_of_addHaar
    (mToK_integrand_memW0 k k hk le_rfl (M j) (hM j) z)
end Auto
