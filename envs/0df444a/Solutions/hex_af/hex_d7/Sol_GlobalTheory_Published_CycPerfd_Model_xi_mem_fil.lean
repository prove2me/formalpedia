-- Prove2me | solution 1 for GlobalTheory.Published.CycPerfd.Model.xi_mem_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:53:20.792269+00:00
-- url     : https://prove2.me/submissions/8e28cf2d-ece0-40d8-9d24-e5312b964d3e

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Theorems.hex_64.hex_11.Thm_GlobalTheory_Published_CycPerfd_Model_theta_xi
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fa.hex_fd.Thm_GlobalTheory_MemLoc_Model_theta_xi
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_6e.hex_79.Thm_ReciprocityTheory_PGsh_Ainf_theta_xi
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CycPerfd GlobalTheory.Published.CycPerfd.Model
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.Published.CycPerfd.Model
theorem _root_.solution (h : PrismaticDieudonnePerfd) (S : CycPerfd p) (G : PDivGroup p S.R) :
    ∃ (M : ModuleCat.{0} (Ainf p S.R)) (φ : M →ₛₗ[(frobenius : Ainf p S.R →+* Ainf p S.R)] M)
      (lie : M →ₛₗ[fontaineTheta S.R p] G.dual.Lie), Function.Surjective lie ∧
      (∀ m, lie m = 0 ↔ ∃ n, φ m = frobenius (xi S.ε) • n) ∧ ∀ m, lie (xi S.ε • m) = 0 := by
  obtain ⟨M, map, φ, lie, du, l, e, h1, -⟩ := h p
  refine ⟨M S G, φ S G, lie S G, (h1 S G).2.2.2.2.2.2.1, (h1 S G).2.2.2.2.2.2.2.1, fun m => ?_⟩
  rw [map_smulₛₗ, theta_xi, zero_smul]
end GlobalTheory.Published.CycPerfd.Model
