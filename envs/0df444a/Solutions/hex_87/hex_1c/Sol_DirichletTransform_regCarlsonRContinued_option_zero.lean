-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_option_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:06:18.30455+00:00
-- url     : https://prove2.me/submissions/28084c36-dc16-460a-87f8-bcf79a8dfcf5

module
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Theorems.hex_b0.hex_bc.Thm_DirichletTransform_exists_carlsonR_center
public import Theorems.hex_49.hex_7b.Thm_DirichletTransform_analyticOnNhd_cpow_carlsonR_center
public import Theorems.hex_6d.hex_cf.Thm_DirichletTransform_IsRegCarlsonContinuation_option_zero
public import Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued


set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι] (t : ℂ)
    {b : Option ι → ℂ} (hb : b none = 0)
    {z : Option ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued t z hz b =
      regCarlsonRContinued t (z ∘ some) (fun i => hz (some i)) (b ∘ some) := by
  obtain ⟨A, hA, hzA⟩ := exists_carlsonR_center hz
  exact IsRegCarlsonContinuation.option_zero (analyticOnNhd_cpow_carlsonR_center t A) hzA
    (isRegCarlsonRContinuation_continued t hz)
    (isRegCarlsonRContinuation_continued t (fun i => hz (some i))) hb
end DirichletTransform
