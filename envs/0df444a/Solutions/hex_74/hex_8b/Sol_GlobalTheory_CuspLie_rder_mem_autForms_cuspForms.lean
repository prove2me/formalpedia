-- Prove2me | solution 1 for GlobalTheory.CuspLie.rder_mem_autForms_cuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:35.515404+00:00
-- url     : https://prove2.me/submissions/7499f2f4-a2b7-41b2-be0c-f83348a154fd

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Theorems.hex_64.hex_d8.Thm_GlobalTheory_CuspLie_isAutFunSm_Rder
import Theorems.hex_e2.hex_59.Thm_GlobalTheory_CuspLie_isKFinite_Rder
import Theorems.hex_1a.hex_db.Thm_GlobalTheory_CuspLie_isCuspFun_Rder
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
open GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspLie
variable {D : D7} {θ : InfF D} {V : HSp D} {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} {φ : GA D V → ℂ}
namespace GlobalTheory.CuspLie
theorem _root_.solution : ∀ (D : D7) (θ : InfF D), IsInfFam θ → ∀ (V : HSp D) (K : Subgroup (GA D V)), K ≤ GinfC V → ∀ τ, ∀ X ∈ lieAt V τ, (∀ φ ∈ autForms θ V K, Rder θ V τ X φ ∈ autForms θ V K) ∧ ∀ φ ∈ cuspForms θ V K, Rder θ V τ X φ ∈ cuspForms θ V K := by
  intro D θ hθ V K hK τ X hX
  refine ⟨fun φ h => ⟨isAutFunSm_Rder hθ hX h.1, isKFinite_Rder hθ hX hK h.1.smooth h.2⟩, fun φ h => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuspForms.1 h
  exact mem_cuspForms.2 ⟨⟨isAutFunSm_Rder hθ hX h1, isCuspFun_Rder hθ hX h1 h2⟩, isKFinite_Rder hθ hX hK h1.smooth h3⟩
end GlobalTheory.CuspLie
