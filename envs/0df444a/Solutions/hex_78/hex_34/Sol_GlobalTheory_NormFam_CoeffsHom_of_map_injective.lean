-- Prove2me | solution 1 for GlobalTheory.NormFam.CoeffsHom.of_map_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:35:01.513605+00:00
-- url     : https://prove2.me/submissions/efc3a0d0-0974-49ac-9427-01875bf59deb

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
import Theorems.hex_70.hex_4e.Thm_GlobalTheory_NormFam_isHomogeneous_of_map_injective
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
theorem _root_.solution {f : R →+* S} (hf : Function.Injective f)
    {p : Polynomial (MvPolynomial σ R)} {a : ℕ}
    (h : CoeffsHom a (Polynomial.map (MvPolynomial.map f) p)) : CoeffsHom a p := by
  intro i
  have := h i
  rw [Polynomial.coeff_map] at this
  exact isHomogeneous_of_map_injective hf this
end CoeffsHom
end GlobalTheory.NormFam
