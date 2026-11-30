-- Prove2me | solution 1 for GlobalTheory.isQProjOver_comp_of_isAffineHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:12.109055+00:00
-- url     : https://prove2.me/submissions/4015285d-69dc-46f2-893f-14df704201ea

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverIffLocallyOfFiniteTypeAndExistsIsAmpl
import Theorems.hex_8d.hex_05.Thm_GlobalTheory_isQProjOver_iff_locallyOfFiniteType_and_exists_isAmpleLB
import Theorems.hex_d0.hex_95.Thm_GlobalTheory_isAmpleLB_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
namespace GlobalTheory
theorem _root_.solution (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f] {s : X ⟶ Sp R}
    (h : IsQProjOver s) : IsQProjOver (f ≫ s) := by
  obtain ⟨hs, L, hL⟩ := (isQProjOver_iff_locallyOfFiniteType_and_exists_isAmpleLB s).1 h
  haveI := hs
  refine (isQProjOver_iff_locallyOfFiniteType_and_exists_isAmpleLB (f ≫ s)).2 ⟨inferInstance, L.pull f, ?_⟩
  exact isAmpleLB_basic.2.2.1 f inferInstance hL
end GlobalTheory
