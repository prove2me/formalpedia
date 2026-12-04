-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrob.unr_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:13:01.805439+00:00
-- url     : https://prove2.me/submissions/26eeca6d-9a04-4904-a381-879ad3ca07c2

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
import Theorems.hex_96.hex_a2.Thm_Formalism_L2_KerInert_RepFrob_nK
import Theorems.hex_9a.hex_1a.Thm_Formalism_L2_KerInert_RepFrob_nadd1
import Theorems.hex_30.hex_88.Thm_Formalism_L2_KerInert_RepFrob_pinv_le_one
import Theorems.hex_5d.hex_29.Thm_Formalism_InvariantFactorPaths_G7_TwoS_pinv_le_one
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrob
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.KerInert.RepFrob
theorem _root_.solution {σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p} (hσ : Formalism.InvariantFactorPaths.G7.UnrOK (MaximalUnramifiedExtension p) p σ) {a : MaximalUnramifiedExtension p} (ha : ‖a‖ ≤ 1) :
    ‖σ a‖ ≤ 1 := by
  obtain ⟨-, -, -, -, h⟩ := hσ
  have h1 : ‖((σ a : MaximalUnramifiedExtension p) : ℂ_[p]) - ((a : MaximalUnramifiedExtension p) : ℂ_[p]) ^ p‖ ≤ 1 := by
    have h0 := h a ha
    rw [nK] at h0
    push_cast at h0
    exact h0.trans pinv_le_one
  have h2 : ‖((a : MaximalUnramifiedExtension p) : ℂ_[p]) ^ p‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by rwa [nK] at ha)
  rw [nK]
  have h3 := nadd1 h1 h2
  rwa [sub_add_cancel] at h3
end Formalism.L2.KerInert.RepFrob
