-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.smul_mem_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:28:25.154081+00:00
-- url     : https://prove2.me/submissions/02467985-68ce-463e-adc9-e7d2d8da3d54

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
import Theorems.hex_d7.hex_5f.Thm_Reformulated_AutPerF_Bst_algebraMap_mem_plus
import Theorems.hex_63.hex_8f.Thm_Reformulated_AutPerF_Bst_logFlat_mem_plus
import Theorems.hex_43.hex_25.Thm_Reformulated_AutPerF_Acris_smul_algebraMap
import Theorems.hex_c0.hex_77.Thm_Reformulated_AutPerF_AinfInv_smul_algebraMap
import Theorems.hex_20.hex_2b.Thm_Reformulated_AutPerF_BcrisPlus_smul_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_d3.hex_fd.Thm_Reformulated_AutPerF_Bcris_smul_algebraMap
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_de.hex_c4.Thm_Reformulated_AutPerF_BdRPlus_smul_algebraMap
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_47.hex_b9.Thm_Reformulated_AutPerF_BdR_smul_algebraMap
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_a1.hex_70.Thm_Reformulated_AutPerF_Bst_smul_algebraMap
import Theorems.hex_07.hex_a6.Thm_Reformulated_AutPerF_Bst_smul_logFlat
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap



set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable {p R}
open Reformulated.AutPerF.Bst
namespace Reformulated.AutPerF.Bst
theorem _root_.solution {G : Type*} [Group G] [MulSemiringAction G R] (g : G) {x : Bst p R}
    (hx : x ∈ plus p R) : g • x ∈ plus p R := by
  refine (show plus p R ≤ (plus p R).comap (MulSemiringAction.toRingHom G _ g) from
    Subring.closure_le.2 ?_) hx
  rintro _ (⟨y, rfl⟩ | ⟨ϖ, rfl⟩)
  · simpa [smul_algebraMap, Bcris.smul_algebraMap] using algebraMap_mem_plus _
  · simpa [smul_logFlat] using logFlat_mem_plus _
end Reformulated.AutPerF.Bst
