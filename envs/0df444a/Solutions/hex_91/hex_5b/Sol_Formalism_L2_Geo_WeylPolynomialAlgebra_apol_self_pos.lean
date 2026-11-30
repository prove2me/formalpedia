-- Prove2me | solution 1 for Formalism.L2.Geo.WeylPolynomialAlgebra.apol_self_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:32.308642+00:00
-- url     : https://prove2.me/submissions/b1f4ecdb-1fb4-48db-91cb-846bebe0bbec

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.L2.Geo.WeylPolynomialAlgebra
variable {σ : Type*}
namespace Formalism.L2.Geo.WeylPolynomialAlgebra
theorem _root_.solution (P : MvPolynomial σ ℝ) (hP : P ≠ 0) : 0 < apol P P := by
  unfold apol
  obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hP)
  refine Finset.sum_pos (fun m hm => ?_) ⟨m, hm⟩
  have h1 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h2 : 0 < m.prod fun _ e => (e.factorial : ℝ) :=
    Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  have h3 : 0 < P.coeff m * P.coeff m := mul_self_pos.mpr h1
  positivity
end Formalism.L2.Geo.WeylPolynomialAlgebra
