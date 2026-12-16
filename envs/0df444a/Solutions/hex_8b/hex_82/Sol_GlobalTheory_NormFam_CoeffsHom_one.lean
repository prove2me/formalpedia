-- Prove2me | solution 1 for GlobalTheory.NormFam.CoeffsHom.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:20.774619+00:00
-- url     : https://prove2.me/submissions/77b8df4f-34d8-450a-bdf8-d59992c3b191

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NormFam
variable {σ R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.NormFam
namespace CoeffsHom
theorem _root_.solution : CoeffsHom (σ := σ) (R := R) 0 1 := by
  intro i
  rw [Polynomial.coeff_one]
  split_ifs
  · exact MvPolynomial.isHomogeneous_one _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
end CoeffsHom
end GlobalTheory.NormFam
