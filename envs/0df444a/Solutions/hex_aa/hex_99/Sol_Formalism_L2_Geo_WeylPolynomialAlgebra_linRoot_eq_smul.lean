-- Prove2me | solution 1 for Formalism.L2.Geo.WeylPolynomialAlgebra.linRoot_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:35:31.800985+00:00
-- url     : https://prove2.me/submissions/35683592-29b4-4c30-a952-40e80b4ee934

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra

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
open Formalism.ShimuraLimitIdentity (Pol)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace Formalism.L2.Geo.WeylPolynomialAlgebra
theorem _root_.solution (ν : Ψ → Fin N → ℝ) :
    Formalism.DegreeFormula.linRoot ν = ∑ x : Ψ × Fin N, (-ν x.1 x.2) • (X x : Pol Ψ N) := by
  unfold Formalism.DegreeFormula.linRoot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [MvPolynomial.smul_eq_C_mul, map_neg, neg_mul]
end Formalism.L2.Geo.WeylPolynomialAlgebra
