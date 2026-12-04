-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrob.frobTw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:28:08.039967+00:00
-- url     : https://prove2.me/submissions/2935c3a8-5250-4447-837a-c3ee6238a87b

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
import Theorems.hex_06.hex_55.Thm_Formalism_L2_KerInert_RepFrob_norm_wK_le
import Theorems.hex_6c.hex_78.Thm_Formalism_L2_KerInert_RepFrob_frob_wK
import Theorems.hex_51.hex_0e.Thm_Formalism_L2_KerInert_RepFrob_finRotate_val
import Theorems.hex_06.hex_59.Thm_Formalism_L2_KerInert_RepFrob_frob_twTK
import Theorems.hex_4b.hex_82.Thm_Formalism_L2_KerInert_RepFrob_twT_mod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b3.hex_c0.Thm_Formalism_L2_Th1_Top_frobExistsH
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm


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
variable (X : Sys p) (E : Formalism.L2.G.Pend.CEmbC X.G)
namespace Formalism.L2.KerInert.RepFrob
theorem _root_.solution (h5 : 5 ≤ p) : FrobTw X E := by
  obtain ⟨σ, hσ⟩ := Formalism.L2.Th1.Top.frobExistsH p h5
  have hσ' : Formalism.InvariantFactorPaths.G7.UnrOK (MaximalUnramifiedExtension p) p σ := hσ
  refine ⟨σ, fun v s => twTK X E v s.val, wK p, hσ', fun v s x => rfl, fun v s x => ?_, fun w => ?_,
    fun w => frob_wK hσ' w, fun w => norm_wK_le w⟩
  · rw [frob_twTK X E hσ']
    apply Subtype.ext
    show twT X E v (s.val + 1) x = twT X E v (finRotate _ s).val x
    rw [twT_mod X E v (s.val + 1), finRotate_val]
  · show Formalism.L2.G.Pend.wToC p w = Formalism.L2.G.Pend.k0ToC p (algebraMap _ _ w)
    exact (Formalism.L2.G.Pend.witt_fraction_to_Cp_algebraMap p w).symm
end Formalism.L2.KerInert.RepFrob
