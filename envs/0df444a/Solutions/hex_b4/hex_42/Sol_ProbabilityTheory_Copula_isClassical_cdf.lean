-- Prove2me | solution 1 for ProbabilityTheory.Copula.isClassical_cdf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T18:52:35.706846+00:00
-- url     : https://prove2.me/submissions/6810ac0a-1fed-4802-bfc7-c8260da75195

module
public import Definitions.hex_32.hex_e5.Def_LeanPool_Copula_Rectangle
public import Definitions.hex_54.hex_22.Def_LeanPool_Copula_Unique
public import Definitions.hex_60.hex_7f.Def_LeanPool_Copula_CDF_Extensionality
public import Definitions.hex_6e.hex_58.Def_LeanPool_Copula_Classical_Basic
public import Theorems.hex_2b.hex_10.Thm_ProbabilityTheory_Copula_cdf_eq_zero_of_coord_eq_zero
public import Theorems.hex_c7.hex_db.Thm_ProbabilityTheory_Copula_cdf_one
public import Theorems.hex_1c.hex_42.Thm_ProbabilityTheory_Copula_cdf_update_one
public import Theorems.hex_12.hex_4c.Thm_ProbabilityTheory_Copula_rectangleIncrement_cdf_nonneg
attribute [local simp] ProbabilityTheory.Copula.cdf_one
attribute [local simp] ProbabilityTheory.Copula.cdf_update_one



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set
open scoped unitInterval
open ProbabilityTheory ProbabilityTheory.Copula
variable {d : ℕ}
namespace ProbabilityTheory.Copula
theorem _root_.solution (C : Copula d) : IsClassical C.cdf where
  normalized := C.cdf_one
  grounded := C.cdf_eq_zero_of_coord_eq_zero
  marginal := C.cdf_update_one
  increasing := C.rectangleIncrement_cdf_nonneg
end ProbabilityTheory.Copula
