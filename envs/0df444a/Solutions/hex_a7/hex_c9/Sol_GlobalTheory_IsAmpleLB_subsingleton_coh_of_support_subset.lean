-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.subsingleton_coh_of_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:23:12.143776+00:00
-- url     : https://prove2.me/submissions/bf63acd6-911d-4427-bdb7-5da98540486e

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_25.hex_1a.Thm_GlobalTheory_coh_subsingleton_of_support_subset
import Theorems.hex_4d.hex_68.Thm_GlobalTheory_IsAmpleLB_exists_cover_of_dim_lt
import Theorems.hex_5f.hex_59.Thm_GlobalTheory_isAffineOpen_finset_biInf_nonzeroLocus
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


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
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution [NoetherianSpace X] (h : IsAmpleLB L)
    (F : X.Modules) [F.IsQuasicoherent] {Z : Set X} (hZ : IsClosed Z) (hF : support F ⊆ Z) {n : ℕ}
    (hn : topologicalKrullDim Z < n) : Subsingleton (coh F n) := by
  obtain ⟨N, -, s, ha, hc⟩ := h.exists_cover_of_dim_lt hZ hn
  exact coh.subsingleton_of_support_subset
    (isAffineOpen_finset_biInf_nonzeroLocus (isLB_lbPow h.isLB N) ha) hZ hF hc (Fintype.card_fin n).le
end IsAmpleLB
end GlobalTheory
