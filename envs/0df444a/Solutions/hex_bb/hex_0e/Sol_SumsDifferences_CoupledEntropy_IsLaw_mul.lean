-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.IsLaw.mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:52:58.757424+00:00
-- url     : https://prove2.me/submissions/628a8865-baa6-449b-8022-53dd1420e882

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_8c.hex_e4.Thm_SumsDifferences_CoupledEntropy_isLaw_of_pushWeight
public import Theorems.hex_cf.hex_33.Thm_SumsDifferences_CoupledEntropy_IsLaw_nonneg_on
public import Theorems.hex_ef.hex_48.Thm_SumsDifferences_CoupledEntropy_pushWeight_mul
public import Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg
public import Theorems.hex_52.hex_6f.Thm_SumsDifferences_productLaw_sum


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
namespace IsLaw
theorem _root_.solution {f g : AddMonoidAlgebra ℝ G} (hf : IsLaw f) (hg : IsLaw g) :
    IsLaw (f * g) :=
  isLaw_of_pushWeight (productLaw_nonneg hf.nonneg_on hg.nonneg_on)
    (productLaw_sum hf.2 hg.2) (pushWeight_mul f g)
end IsLaw
end SumsDifferences.CoupledEntropy
