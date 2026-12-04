-- Prove2me | solution 1 for GlobalTheory.exists_mem_finite_subset_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:43.668845+00:00
-- url     : https://prove2.me/submissions/2e78abc2-b32c-46bc-aa87-57eb3410faf3

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_42.hex_80.Thm_GlobalTheory_exists_finite_subset_nonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {k : Type v} [Field k] [Infinite k] [Algebra k Γ(X, ⊤)]
namespace GlobalTheory
theorem _root_.solution [Module k L.Sec] [IsScalarTower k Γ(X, ⊤) L.Sec]
    (W : Submodule k L.Sec) {S : Set X} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ s ∈ W, x ∈ nonzeroLocus s) : ∃ s ∈ W, S ⊆ nonzeroLocus s :=
  have ⟨w, hw⟩ := exists_finite_subset_nonzeroLocus (k := k) (W := W)
    ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun c w => (algebraMap_smul Γ(X, ⊤) c w.1).symm⟩ hS
    fun x hx => have ⟨s, hs, hx⟩ := h x hx; ⟨⟨s, hs⟩, hx⟩
  ⟨w, w.2, hw⟩
end GlobalTheory
