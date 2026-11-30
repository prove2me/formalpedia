-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:38.19298+00:00
-- url     : https://prove2.me/submissions/f047615f-b57a-49de-8415-d33712a70c5d

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Theorems.hex_18.hex_cd.Thm_GroundTheory_Arith_Abelian_knBound_of_rel
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
variable (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hall : ∀ P, P ∈ E0Set K W) : KNBound K W 1 := by
  have := knBound_of_rel K W (∅ : Finset Unit) (fun _ _ => True)
    (fun P hP => absurd (hall P) hP) (fun P _ _ hP => absurd (hall P) hP)
  simpa using this
end GroundTheory.Arith.Abelian
