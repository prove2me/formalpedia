-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonRContinued_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:51:10.617905+00:00
-- url     : https://prove2.me/submissions/8e53eaa7-7b01-453e-88c1-360f85e9563f

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Theorems.hex_7f.hex_ef.Thm_DirichletTransform_TwoVariable_regEqualRContinued_secondQuadratic
public import Theorems.hex_21.hex_f5.Thm_DirichletTransform_TwoVariable_regRContinued_secondQuadratic


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) :
    regCarlsonRContinued t (pair x y) hz (pair β β) =
      quadraticGammaRatio β * regEqualRContinued t x y hz β := by
  obtain ⟨u, hu, _, hup⟩ := exists_right_root (show 0 < x.re from hz 0)
  obtain ⟨v, hv, _, hvp⟩ := exists_right_root (show 0 < y.re from hz 1)
  subst x; subst y
  have hroot := secondQuadraticDomain_of_right_roots hup hvp
  rw [regEqualRContinued_secondQuadratic t β u v hroot]
  exact regRContinued_secondQuadratic t β u v hroot
end DirichletTransform.TwoVariable
