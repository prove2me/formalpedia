-- Prove2me | solution 1 for DiscreteGroups.sglob.DzLc.monotone_twoBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:44:50.602202+00:00
-- url     : https://prove2.me/submissions/af5fb570-4b1a-4e92-b2e7-f505f35ec4eb

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



set_option autoImplicit false
noncomputable section
open Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {F : Type} [Field F] {N : ℕ}
namespace DiscreteGroups.sglob.DzLc
theorem _root_.solution (a : ℕ) : Monotone (GlobalTheory.FiniteGL.twoBlocks N a) := by
  intro i j hij
  have : (i : ℕ) ≤ j := hij
  simp only [GlobalTheory.FiniteGL.twoBlocks]
  split_ifs <;> omega
end DiscreteGroups.sglob.DzLc
