-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.card_autL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:01.781042+00:00
-- url     : https://prove2.me/submissions/87df4423-f8b6-4a9e-8cac-07d08471a921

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
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_9a.hex_83.Thm_P2M_Formalism_MainNotions_StandardLattice_cj_cj__4b40882d1f37
import Theorems.hex_a6.hex_69.Thm_Formalism_MainNotions_StandardLattice_tMap_cj
import Theorems.hex_f2.hex_83.Thm_Formalism_MainNotions_StandardLattice_isoSymm
import Theorems.hex_0c.hex_f2.Thm_Formalism_MainNotions_StandardLattice_cj_isom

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
theorem _root_.solution (e : V ≃ₗ[K] V') (he : ∀ x y, h' (e x) (e y) = h x y) (M : Submodule (𝓞 K) V) :
    Nat.card (autL h M) = Nat.card (autL h' (tMap e M)) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨cj e g.1, cj_isom e he g.1 g.2.1, ?_⟩
      invFun := fun g => ⟨cj e.symm g.1, cj_isom e.symm (isoSymm e he) g.1 g.2.1, ?_⟩
      left_inv := fun g => Subtype.ext (cj_cj e g.1)
      right_inv := fun g => Subtype.ext (cj_cj' e g.1) }
  · have h2 := g.2.2
    rw [gmap_eq_tMap] at h2 ⊢
    rw [tMap_cj, h2]
  · have h2 := g.2.2
    rw [gmap_eq_tMap] at h2 ⊢
    have h3 := tMap_cj e.symm g.1 (tMap e M)
    rw [tMap_symm, h2, tMap_symm] at h3
    exact h3
end Formalism.MainNotions.StandardLattice
