-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regEqualLContinued_secondQuadratic_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:31:40.162133+00:00
-- url     : https://prove2.me/submissions/48f72cdc-54ba-4af1-8632-40e3f63f373b

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_07.hex_58.Thm_DirichletTransform_TwoVariable_deriv_regRContinued_exponent_transfer
public import Theorems.hex_7f.hex_ef.Thm_DirichletTransform_TwoVariable_regEqualRContinued_secondQuadratic


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ)
    (hz : SecondQuadraticDomain x y) :
    regEqualLContinued t (x ^ 2) (y ^ 2) hz.1 β =
      regCarlsonLContinued t (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
        (pair (2 * β + t) (1 / 2 - β - t)) +
      regRParameterTransfer t (2 * β + t) (1 / 2 - β - t)
        (arithmeticMeanSq x y) (geometricMeanSq x y) hz.2 := by
  have heq : (fun s => regEqualRContinued s (x ^ 2) (y ^ 2) hz.1 β) =
      (fun s => regCarlsonRContinued s
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
        (pair (2 * β + s) (1 / 2 - β - s))) :=
    funext fun s => regEqualRContinued_secondQuadratic s β x y hz
  change deriv (fun s => regEqualRContinued s (x ^ 2) (y ^ 2) hz.1 β) t = _
  rw [heq]
  exact deriv_regRContinued_exponent_transfer t (2 * β) (1 / 2 - β)
    (arithmeticMeanSq x y) (geometricMeanSq x y) hz.2
end DirichletTransform.TwoVariable
