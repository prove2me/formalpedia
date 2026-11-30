-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:27:48.753075+00:00
-- url     : https://prove2.me/submissions/253367cf-e39e-45ba-b335-6b01a3a4f711

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_13.hex_18.Thm_GlobalTheory_mem_nonzeroLocus_iff_basicOpen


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
variable {X : Scheme.{0}} {L M : LB X}
namespace GlobalTheory
theorem _root_.solution (s t : M.Sec) :
    nonzeroLocus (s + t) ≤ nonzeroLocus s ⊔ nonzeroLocus t := fun x hx => by
  obtain ⟨k, hk⟩ := exists_chart_of_mem_nonzeroLocus hx
  rw [mem_nonzeroLocus_iff_basicOpen _ hk, X.mem_basicOpen _ x hk, LB.add_f,
    map_add] at hx
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hx with h | h
  · exact Or.inl (basicOpen_le_nonzeroLocus s k ((X.mem_basicOpen _ x hk).2 h))
  · exact Or.inr (basicOpen_le_nonzeroLocus t k ((X.mem_basicOpen _ x hk).2 h))
end GlobalTheory
