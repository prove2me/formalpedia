-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_mem_map_mk__of_isHomogeneousElem_dd9fe157a62d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:26:13.558133+00:00
-- url     : https://prove2.me/submissions/e7b89976-79d0-4c65-9c99-3afafd72d63e

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
namespace Nikodym.LowerBound
theorem _root_.solution {x : MvPolynomial (Fin n) K ⧸ J} {t : ℕ}
    (hx : IsHomogeneousElem J x t) :
    x ∈ (homogeneousSubmodule (Fin n) K t).map (Ideal.Quotient.mkₐ K J).toLinearMap := by
  obtain ⟨G, hG, rfl⟩ := hx
  exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ K J).toLinearMap) hG
end Nikodym.LowerBound
