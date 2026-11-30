-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.hostDegree_of_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:05:16.290517+00:00
-- url     : https://prove2.me/submissions/cbb213ef-f1cf-4553-a1dc-fa00c0d7700c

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
import Theorems.hex_b7.hex_4b.Thm_Formalism_LogVandermondeBounds_StandardLattice_primeOrderFinrank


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
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (hfin : Module.finrank ℚ D.host.E = 2 * D.R.f) : PrimeSumLogBound D := by
  let _ := D.host.cmStar
  intro g hg A _ hA hA1
  let b := (D.sp.X 0).frame
  let φ : ((D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) →* Matrix (Fin (D.sp.X 0).rank) (Fin (D.sp.X 0).rank) D.host.E :=
    ((LinearMap.toMatrixAlgEquiv b : _ ≃ₐ[D.host.E] _) : _ →* _).comp
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom)
  have hinj : Function.Injective φ := by
    intro x y hxy
    have : (x : (D.sp.X 0).V →ₗ[D.host.E] (D.sp.X 0).V) = y := (LinearMap.toMatrixAlgEquiv b).injective hxy
    exact LinearEquiv.toLinearMap_injective this
  have h := Formalism.LogVandermondeBounds.StandardLattice.primeOrderFinrank D.host.E (D.sp.X 0).rank g (φ A) hg
    (by rw [← map_pow, hA, map_one]) (fun h => hA1 (hinj (by rw [h, map_one])))
  rw [hfin, D.sp.rank0] at h
  exact h
end Formalism.MainNotions.StandardLattice
