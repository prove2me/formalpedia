-- Prove2me | solution 1 for Formalism.L2.Geo.WeylPolynomialAlgebra.polarization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:44:04.101294+00:00
-- url     : https://prove2.me/submissions/5b0c40f8-c6d4-40c2-ba9c-9091c84a72b6

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Theorems.hex_69.hex_f1.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_Qp_eq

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
variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
namespace Formalism.L2.Geo.WeylPolynomialAlgebra
theorem _root_.solution (ℓ : ι → R) (s : Finset ι) :
    (s.card.factorial : R) * ∏ i ∈ s, ℓ i =
      ∑ S ∈ s.powerset, (-1) ^ (s.card - S.card) * (∑ i ∈ S, ℓ i) ^ s.card := by
  have := Qp_eq ℓ s s.card le_rfl
  rw [if_pos rfl] at this
  exact this.symm
end Formalism.L2.Geo.WeylPolynomialAlgebra
