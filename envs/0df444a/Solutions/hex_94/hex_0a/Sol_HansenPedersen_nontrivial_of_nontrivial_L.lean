-- Prove2me | solution 1 for HansenPedersen.nontrivial_of_nontrivial_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:51.783942+00:00
-- url     : https://prove2.me/submissions/66798de1-bfaa-4b74-8e8d-1a6beb6c6edf

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
namespace HansenPedersen
theorem _root_.solution
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial (L K)] :
    Nontrivial K := by
  by_contra hK
  haveI : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
  exact zero_ne_one (Subsingleton.elim (0 : L K) (1 : L K))
end HansenPedersen
