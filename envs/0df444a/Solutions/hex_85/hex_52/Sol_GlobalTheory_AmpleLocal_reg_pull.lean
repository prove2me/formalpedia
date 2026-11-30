-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.reg_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:09:36.256464+00:00
-- url     : https://prove2.me/submissions/4df6fc94-b0ec-4fbe-b6a7-22905d6f1b3a

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_AmpleLocal_mem_reg_iff
import Theorems.hex_56.hex_fd.Thm_GlobalTheory_AmpleLocal_reg_gs
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_AmpleLocal_reg_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (h : Y ⟶ Z) {V : Z.Opens} {F : Fn Z} (hF : F ∈ Reg V) : pb h F ∈ Reg (h ⁻¹ᵁ V) := by
  obtain ⟨a, ha⟩ := mem_reg_iff.1 hF
  exact reg_congr (reg_gs h V a) fun y hy => (gs_stalkMap h y V hy a).trans (congrArg _ (ha _ hy))
end GlobalTheory.AmpleLocal
