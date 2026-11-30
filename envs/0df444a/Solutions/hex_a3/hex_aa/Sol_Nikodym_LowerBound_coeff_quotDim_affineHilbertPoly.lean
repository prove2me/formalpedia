-- Prove2me | solution 1 for Nikodym.LowerBound.coeff_quotDim_affineHilbertPoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:50:16.129999+00:00
-- url     : https://prove2.me/submissions/dfe8af6d-904c-4345-8b09-2a6ccfe7c950

import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Polynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hF : DegreeFacts K d)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    (affineHilbertPoly I).coeff (quotDim I) = (degree I : ℚ) / (quotDim I).factorial := by
  have h := hF.natDegree_affineHilbertPoly I ‹_›
  calc (affineHilbertPoly I).coeff (quotDim I)
      = (affineHilbertPoly I).coeff (affineHilbertPoly I).natDegree := by rw [h]
    _ = (affineHilbertPoly I).leadingCoeff := coeff_natDegree
    _ = (degree I : ℚ) / (quotDim I).factorial := hF.leadingCoeff_affineHilbertPoly I ‹_›
end Nikodym.LowerBound
