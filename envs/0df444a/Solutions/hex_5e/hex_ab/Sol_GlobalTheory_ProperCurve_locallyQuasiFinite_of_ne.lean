-- Prove2me | solution 1 for GlobalTheory.ProperCurve.locallyQuasiFinite_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:28.860926+00:00
-- url     : https://prove2.me/submissions/f918757a-c0b5-444e-89ca-9a9f2f72d17c

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_68.hex_43.Thm_GlobalTheory_ProperCurve_isClosed_singleton
import Theorems.hex_fa.hex_11.Thm_GlobalTheory_ProperCurve_finite_of_isClosed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder
namespace GlobalTheory.ProperCurve
theorem _root_.solution [NoetherianSpace C] (hd : topologicalKrullDim C = 1) {Y : Scheme.{0}}
    (φ : C ⟶ Y) [IsProper φ] {x₀ : C} (h : φ x₀ ≠ φ (genericPoint C)) : LocallyQuasiFinite φ := by
  refine .of_finite_preimage_singleton φ fun y => ?_
  by_cases hx : ∃ x, x ≠ genericPoint C ∧ φ x = y
  · obtain ⟨x, hx, rfl⟩ := hx
    have hc : IsClosed (φ ⁻¹' {φ x}) := by
      refine IsClosed.preimage φ.continuous ?_
      rw [← Set.image_singleton]
      exact φ.isClosedMap _ (isClosed_singleton hd hx)
    refine finite_of_isClosed hd hc fun hη => h ?_
    exact ((genericPoint_specializes x₀).mem_closed hc hη).trans hη.symm
  · refine (Set.finite_singleton (genericPoint C)).subset fun x hx' => ?_
    by_contra hne
    exact hx ⟨x, hne, hx'⟩
end GlobalTheory.ProperCurve
