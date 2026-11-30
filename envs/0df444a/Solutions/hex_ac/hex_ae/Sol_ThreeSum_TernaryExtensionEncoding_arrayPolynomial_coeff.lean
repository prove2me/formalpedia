-- Prove2me | solution 1 for ThreeSum.TernaryExtensionEncoding.arrayPolynomial_coeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:08:56.55676+00:00
-- url     : https://prove2.me/submissions/c3d491d2-16ac-4f8a-9f57-cbe32ef0d074

import Definitions.hex_45.hex_f2.Def_Submission_ThreeSum_TernaryExtensionDecoded
import Definitions.hex_73.hex_df.Def_Submission_ThreeSum_LightPolynomialProductCheck
import Definitions.hex_45.hex_c6.Def_Submission_ThreeSum_TernaryExtensionProductSemantics
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_bf.hex_62.Thm_ThreeSum_LightPolynomialCoefficient_raw_zero
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightPolynomialCoefficient.raw_zero



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryExtensionEncoding
open Polynomial Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000
namespace ThreeSum.TernaryExtensionEncoding
theorem _root_.solution (n k : ℕ) (a : ℕ → ℕ) :
    (arrayPolynomial (p := p) n a).coeff k=if k<n then (a k : ZMod p) else 0 := by
  simp [arrayPolynomial,finsetSum_coeff,coeff_monomial]
end ThreeSum.TernaryExtensionEncoding
