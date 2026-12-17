-- Prove2me | solution 1 for P2M_GlobalTheory_NormFam_exists_map_eq_of_coeff_mem_range__ded3fd3b9abe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:42:48.922952+00:00
-- url     : https://prove2.me/submissions/766283b7-51f9-4733-833a-67ed7c353c1d

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
import Theorems.hex_fc.hex_ea.Thm_GlobalTheory_NormFam_exists_map_eq_of_coeff_mem_range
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
theorem _root_.solution (f : R →+* S) (P : Polynomial (MvPolynomial σ S))
    (h : ∀ i m, ∃ r, f r = (P.coeff i).coeff m) :
    ∃ P₀ : Polynomial (MvPolynomial σ R), Polynomial.map (MvPolynomial.map f) P₀ = P := by
  have : P ∈ (Polynomial.mapRingHom (MvPolynomial.map f)).range := by
    rw [Polynomial.mem_map_range]
    intro i
    obtain ⟨q₀, hq₀⟩ := exists_map_eq_of_coeff_mem_range f (P.coeff i) (h i)
    exact ⟨q₀, hq₀⟩
  obtain ⟨P₀, hP₀⟩ := this
  exact ⟨P₀, hP₀⟩
end GlobalTheory.NormFam
