-- Prove2me | solution 1 for GlobalTheory.PDivGroup.rigExt_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T12:21:00.11448+00:00
-- url     : https://prove2.me/submissions/ed8ae7f5-c381-425b-9d23-e0c431b1c2d5

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_61.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
import Theorems.hex_49.hex_53.Thm_GlobalTheory_PDivGroup_finrank_rigExt
import Theorems.hex_ed.hex_e9.Thm_GlobalTheory_PDivGroup_finrank_omega_add_finrank_dual_omega
import Theorems.hex_92.hex_21.Thm_GlobalTheory_PDivGroup_ker_rigExtMap_eq_range_of_field
import Theorems.hex_ce.hex_33.Thm_GlobalTheory_PDivGroup_range_rigExtMap_relFrob
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a9.hex_c9.Thm_GlobalTheory_PDivGroup_range_rigExtMap_verschiebung_le
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_PDivGroup_relFrob_comp_verschiebung
import Theorems.hex_09.hex_b2.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_comp_rigOfOmega
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_PDivGroup_verschiebung_comp_relFrob
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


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
open CategoryTheory TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime]
variable (hW : Published.BarsottiTateDieudonne.WittModule) {K : Type} [Field K] (h : (p : K) = 0)
include hW h
omit hW h hp
namespace GlobalTheory.PDivGroup
theorem _root_.solution (hW : Published.BarsottiTateDieudonne.WittModule) (p : ℕ) [Fact p.Prime] (K : Type)
    [Field K] (h : (p : K) = 0) (G : PDivGroup p K) :
    Module.Finite K G.RigExt ∧ Module.finrank K G.RigExt = G.height ∧
    Module.finrank K G.omega + Module.finrank K G.dual.omega = G.height ∧
    LinearMap.range (rigExtMap (verschiebung h G)) = LinearMap.range (frobTwist h G).rigOfOmega ∧
    LinearMap.ker (rigExtMap (relFrob h G)) = LinearMap.range (frobTwist h G).rigOfOmega ∧
    LinearMap.ker (rigExtMap (verschiebung h G)) = LinearMap.range (rigExtMap (relFrob h G)) ∧
    LinearMap.range (rigExtMap (relFrob h G)) = Submodule.span K (Set.range (absFrob h G).rig) := by
  have h1 := ker_rigExtMap_eq_range_of_field hW h (relFrob_comp_verschiebung h G)
    (verschiebung_comp_relFrob h G)
  have h2 := range_rigExtMap_verschiebung_le h G
  have h3 := LinearMap.range_le_ker_iff.2 (rigExtMap_relFrob_comp_rigOfOmega h G)
  exact ⟨(finrank_rigExt hW h G).1, (finrank_rigExt hW h G).2,
    finrank_omega_add_finrank_dual_omega hW h G, le_antisymm h2 (h1 ▸ h3), le_antisymm (h1 ▸ h2) h3,
    ker_rigExtMap_eq_range_of_field hW h (verschiebung_comp_relFrob h G)
      (relFrob_comp_verschiebung h G), range_rigExtMap_relFrob h G⟩
end GlobalTheory.PDivGroup
