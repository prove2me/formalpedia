-- Prove2me | solution 1 for SYK.normalizedHamiltonian_self_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:47.548779+00:00
-- url     : https://prove2.me/submissions/185370e1-5571-4f4a-8d8e-11e97aba5252

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Theorems.hex_43.hex_43.Thm_SYK_hamiltonian_self_adjoint


set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
open SYK
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (g : CouplingSpace P.N P.q) :
    star (normalizedHamiltonian P M g) =
      normalizedHamiltonian P M g := by
  exact hamiltonian_self_adjoint P M _
end SYK
