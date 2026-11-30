-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.localSection_mem_smoothPrincipalSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:14.190264+00:00
-- url     : https://prove2.me/submissions/5020f441-1cc5-4231-ad69-a438e6fc329a

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_55.hex_10.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_mem_principalSeries
import Theorems.hex_00.hex_c4.Thm_GroundTheory_Automorphic_GodementSectionLocal_isSmooth_localSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped NNReal ValuativeRel
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementSectionLocal
theorem _root_.solution {χ₁ : Fˣ →* ℂˣ} (h₁ : Continuous χ₁)
    (χ₂ : Fˣ →* ℂˣ) (s : ℂ) {Φ : (Fin 2 → F) → ℂ} (hΦ : Φ ∈ schwartzBruhat2 F) :
    localSection χ₁ χ₂ s Φ ∈ smoothPrincipalSeries χ₁ χ₂ s :=
  ⟨localSection_mem_principalSeries χ₁ χ₂ s Φ, isSmooth_localSection h₁ χ₂ s hΦ⟩
end GroundTheory.Automorphic.GodementSectionLocal
