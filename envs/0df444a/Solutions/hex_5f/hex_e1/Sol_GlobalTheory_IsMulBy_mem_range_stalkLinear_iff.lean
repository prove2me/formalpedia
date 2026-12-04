-- Prove2me | solution 1 for GlobalTheory.IsMulBy.mem_range_stalkLinear_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:05:40.007318+00:00
-- url     : https://prove2.me/submissions/22ec02db-f6fd-498f-a216-9a46c7735f49

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_e5.hex_c2.Thm_GlobalTheory_IsMulBy_mem_range_app_iff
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
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
open GlobalTheory.IsMulBy
variable {φ : G ⟶ F} {s : L.Sec}
namespace GlobalTheory.IsMulBy
theorem _root_.solution (H : IsMulBy φ s) (i : L.ι) {x : X} (hx : x ∈ L.U i)
    (t : (F.presheaf.stalk x :)) :
    t ∈ Set.range (stalkLinear φ x) ↔ ∃ u, X.presheaf.germ _ x hx (s.f i) • u = t := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨V, hV, hxV, u, rfl⟩ := exists_germ_eq_of_mem hx u
    obtain ⟨w, hw⟩ := (H.mem_range_app_iff i hV _).1 ⟨u, rfl⟩
    refine ⟨F.presheaf.germ V x hxV w, ?_⟩
    rw [stalkLinear_germ, ← hw, QCoh.germ_smul]
    exact congrArg (· • _) (Cartier.germ_resG hV x hxV _).symm
  · rintro ⟨u, rfl⟩
    obtain ⟨V, hV, hxV, u, rfl⟩ := exists_germ_eq_of_mem hx u
    obtain ⟨w, hw⟩ := (H.mem_range_app_iff i hV _).2 ⟨u, rfl⟩
    refine ⟨G.presheaf.germ V x hxV w, ?_⟩
    rw [stalkLinear_germ, hw, QCoh.germ_smul]
    exact congrArg (· • _) (Cartier.germ_resG hV x hxV _)
end GlobalTheory.IsMulBy
