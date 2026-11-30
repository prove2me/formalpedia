-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.tMap_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:14.072264+00:00
-- url     : https://prove2.me/submissions/207dab78-8b47-4dfc-84d1-a6ef341b82be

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
import Theorems.hex_6a.hex_0f.Thm_P2M_Formalism_MainNotions_StandardLattice_tMap_symm__f0f370a4062c
import Theorems.hex_66.hex_59.Thm_Formalism_MainNotions_StandardLattice_gmap_eq_tMap
import Theorems.hex_a6.hex_69.Thm_Formalism_MainNotions_StandardLattice_tMap_cj
import Theorems.hex_f2.hex_83.Thm_Formalism_MainNotions_StandardLattice_isoSymm
import Theorems.hex_0c.hex_f2.Thm_Formalism_MainNotions_StandardLattice_cj_isom
import Theorems.hex_8c.hex_98.Thm_Formalism_MainNotions_StandardLattice_tMap_genus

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
theorem _root_.solution (e : V ≃ₗ[K] V') (he : ∀ x y, h' (e x) (e y) = h x y) (L : Submodule (𝓞 K) V)
    (s : Finset (Submodule (𝓞 K) V)) (hs : IsClassReps h L s) :
    IsClassReps h' (tMap e L) (s.map ⟨tMap e, tMap_inj e⟩) := by
  refine ⟨fun M' hM' => ?_, fun M' hM' => ?_⟩
  · obtain ⟨M, hM, rfl⟩ := Finset.mem_map.1 hM'
    exact tMap_genus e he L M (hs.1 M hM)
  · have h1 : tMap e.symm M' ∈ genus h L := by
      have := tMap_genus e.symm (isoSymm e he) _ _ hM'
      rwa [tMap_symm] at this
    obtain ⟨N, ⟨hN, g, hg, hgN⟩, huniq⟩ := hs.2 _ h1
    refine ⟨tMap e N, ⟨Finset.mem_map.2 ⟨N, hN, rfl⟩, cj e g, cj_isom e he g hg, ?_⟩, ?_⟩
    · rw [gmap_eq_tMap] at hgN ⊢
      rw [tMap_cj, hgN, tMap_symm']
    · rintro N'' ⟨hN'', g'', hg'', hgN''⟩
      obtain ⟨N2, hN2, rfl⟩ := Finset.mem_map.1 hN''
      have : N2 = N := by
        refine huniq N2 ⟨hN2, cj e.symm g'', cj_isom e.symm (isoSymm e he) g'' hg'', ?_⟩
        rw [gmap_eq_tMap] at hgN'' ⊢
        have h2 := tMap_cj e.symm g'' (tMap e N2)
        rw [tMap_symm] at h2
        show tMap (cj e.symm g'') N2 = tMap e.symm M'
        rw [h2]
        exact congrArg _ hgN''
      rw [this]
      rfl
end Formalism.MainNotions.StandardLattice
