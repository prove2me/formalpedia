-- Prove2me | solution 1 for Formalism.L2.Geo.WeylPolynomialAlgebra.ell_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:37.893228+00:00
-- url     : https://prove2.me/submissions/de50a0b4-b41b-4327-aeda-ceddf458b6f9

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
theorem _root_.solution (t : Ψ × Fin N × Fin N) : (ell t : Pol Ψ N).IsHomogeneous 1 :=
  (isHomogeneous_X ℝ _).sub (isHomogeneous_X ℝ _)
end Formalism.L2.Geo.WeylPolynomialAlgebra
