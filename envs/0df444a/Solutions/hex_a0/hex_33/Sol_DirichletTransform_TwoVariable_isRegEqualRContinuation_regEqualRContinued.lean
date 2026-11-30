-- Prove2me | solution 1 for DirichletTransform.TwoVariable.isRegEqualRContinuation_regEqualRContinued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:02:56.002899+00:00
-- url     : https://prove2.me/submissions/3f235da0-02ed-4e1a-8d6b-e146c3c1dcd2

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    IsRegEqualRContinuation t x y (regEqualRContinued t x y hz) :=
  (exists_isRegEqualRContinuation t x y hz).choose_spec
end DirichletTransform.TwoVariable
