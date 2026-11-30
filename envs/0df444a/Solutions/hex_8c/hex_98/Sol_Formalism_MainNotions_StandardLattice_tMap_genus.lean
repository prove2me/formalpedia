-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.tMap_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:28.309287+00:00
-- url     : https://prove2.me/submissions/ae478fd5-e34e-4384-9299-ab7618af1f26

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_66.hex_59.Thm_Formalism_MainNotions_StandardLattice_gmap_eq_tMap
import Theorems.hex_a6.hex_69.Thm_Formalism_MainNotions_StandardLattice_tMap_cj
import Theorems.hex_0c.hex_f2.Thm_Formalism_MainNotions_StandardLattice_cj_isom
import Theorems.hex_a4.hex_7f.Thm_Formalism_MainNotions_StandardLattice_tMap_loc
import Theorems.hex_4e.hex_ea.Thm_Formalism_MainNotions_StandardLattice_tMap_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence
variable {K V V' : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (e : V ≃ₗ[K] V') (he : ∀ x y, h' (e x) (e y) = h x y) (L M : Submodule (𝓞 K) V)
    (hM : M ∈ genus h L) : tMap e M ∈ genus h' (tMap e L) := by
  refine ⟨tMap_lattice e M hM.1, fun p hp => ?_⟩
  obtain ⟨g, hg, hgL⟩ := hM.2 p hp
  refine ⟨cj e g, cj_isom e he g hg, ?_⟩
  rw [gmap_eq_tMap] at hgL ⊢
  rw [← tMap_loc, tMap_cj, hgL, tMap_loc]
end Formalism.MainNotions.StandardLattice
