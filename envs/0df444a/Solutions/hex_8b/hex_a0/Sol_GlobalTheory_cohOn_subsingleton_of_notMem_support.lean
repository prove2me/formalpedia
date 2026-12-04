-- Prove2me | solution 1 for GlobalTheory.cohOn.subsingleton_of_notMem_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:34.229524+00:00
-- url     : https://prove2.me/submissions/7d929508-b711-4815-b466-51279ba5cbef

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_01.hex_43.Thm_GlobalTheory_QCoh_support_eq_empty_iff
import Theorems.hex_00.hex_df.Thm_GlobalTheory_QCoh_support_restrict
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{u}} {F : X.Modules}
namespace GlobalTheory
namespace cohOn
theorem _root_.solution {W : X.Opens} (h : ∀ x ∈ W, x ∉ support F) (n : ℕ) :
    Subsingleton (cohOn F W n) := by
  have hz : IsZero (F.restrict W.ι) := by
    rw [← support_eq_empty_iff, support_restrict]
    exact Set.eq_empty_iff_forall_notMem.2 fun y hy => h _ y.2 hy
  have := cohOn.subsingleton_of_isZero hz ⊤ n
  exact (cohOn.restrictEquiv ℤ (fun r => (map_intCast _ r).trans (eq_intCast _ r).symm) F
    W.ι_image_top n).toEquiv.subsingleton
end cohOn
end GlobalTheory
