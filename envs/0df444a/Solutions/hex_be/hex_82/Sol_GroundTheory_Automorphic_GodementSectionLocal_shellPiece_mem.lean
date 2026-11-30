-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.shellPiece_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:58:01.399457+00:00
-- url     : https://prove2.me/submissions/617551b7-0417-4b34-b5ea-4a8de795df52

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_ce.hex_26.Thm_GroundTheory_Automorphic_GodementSectionLocal_isClopen_shellAt
import Theorems.hex_d7.hex_fe.Thm_GroundTheory_Automorphic_GodementSectionLocal_shellAt_zero
import Theorems.hex_23.hex_50.Thm_GroundTheory_Automorphic_GodementSectionLocal_comp_smul_mem_schwartzBruhat2
import Theorems.hex_77.hex_40.Thm_GroundTheory_Automorphic_GodementSectionLocal_indicator_mem_schwartzBruhat2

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
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementSectionLocal
theorem _root_.solution {Φ : (Fin 2 → F) → ℂ} (hΦ : Φ ∈ schwartzBruhat2 F) (m : ℤ) :
    shellPiece Φ m ∈ schwartzBruhat2 F := by
  refine indicator_mem_schwartzBruhat2 (n := 0) ?_ (fun x hx ↦ hx.1)
    (comp_smul_mem_schwartzBruhat2 hΦ _).1
  rw [← shellAt_zero]
  exact isClopen_shellAt 0
end GroundTheory.Automorphic.GodementSectionLocal
