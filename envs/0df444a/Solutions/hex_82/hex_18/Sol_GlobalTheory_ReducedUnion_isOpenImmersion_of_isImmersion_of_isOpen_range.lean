-- Prove2me | solution 1 for GlobalTheory.ReducedUnion.isOpenImmersion_of_isImmersion_of_isOpen_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:15.556279+00:00
-- url     : https://prove2.me/submissions/615b9e62-e9a7-4c1a-8d30-e1f311ae08eb

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_bc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClosedSubschemeOpenPieces
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ReducedUnion
namespace GlobalTheory.ReducedUnion
theorem _root_.solution {X Y : Scheme.{0}} (e : X ⟶ Y)
    [IsImmersion e] [IsReduced Y] (h : IsOpen (Set.range e)) : IsOpenImmersion e := by
  let V : Y.Opens := ⟨Set.range e, h⟩
  have hV : Set.range e ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact subset_rfl
  let j : X ⟶ V.toScheme := IsOpenImmersion.lift V.ι e hV
  have hj : j ≫ V.ι = e := IsOpenImmersion.lift_fac _ _ _
  have hs : Function.Surjective j := fun y => by
    obtain ⟨c, hc⟩ : V.ι y ∈ Set.range e := y.2
    refine ⟨c, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← hc, ← hj]
    rfl
  have : Surjective j := ⟨hs⟩
  have : IsImmersion (j ≫ V.ι) := by rw [hj]; infer_instance
  have : IsImmersion j := IsImmersion.of_comp j V.ι
  have : IsClosedImmersion j :=
    .of_isPreimmersion _ (by rw [hs.range_eq]; exact isClosed_univ)
  have : IsReduced V.toScheme := isReduced_of_isOpenImmersion V.ι
  have : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  rw [← hj]
  infer_instance
end GlobalTheory.ReducedUnion
