-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.multiplicity_equality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:47.455255+00:00
-- url     : https://prove2.me/submissions/4f512f28-4e90-4099-b136-549007bab036

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_56.hex_57.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_CentralCharacterLocalHolds
import Theorems.hex_85.hex_f8.Thm_Formalism_L2_PairingIndexBounds_Rec_oSmul
import Theorems.hex_16.hex_64.Thm_Formalism_L2_PairingIndexBounds_Rec_kE_mem
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution : MMeq := by
  intro D cc N N' L L'
  apply le_antisymm
  · rw [MM, AddSubgroup.closure_le]
    rintro y ⟨c, hc, A, hA, rfl⟩
    have : ((c : D.host.K) : D.host.E) • A = kE D c • A := by
      rw [oSmul]; rfl
    rw [this]
    exact Submodule.smul_mem_smul (kE_mem D cc c hc) hA
  · intro y hy
    change y ∈ ccE D cc • YYl D L L' at hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro x hx A hA
      induction hx using Submodule.span_induction generalizing A with
      | mem x hx =>
        obtain ⟨c, hc, hxc⟩ := hx
        apply AddSubgroup.subset_closure
        refine ⟨c, hc, A, hA, ?_⟩
        rw [oSmul, hxc]
      | zero => rw [zero_smul]; exact AddSubgroup.zero_mem _
      | add x₁ x₂ _ _ h1 h2 => rw [add_smul]; exact AddSubgroup.add_mem _ (h1 A hA) (h2 A hA)
      | smul r x _ h1 =>
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact h1 _ (Submodule.smul_mem _ r hA)
    · intro a b ha hb; exact AddSubgroup.add_mem _ ha hb
end Formalism.L2.PairingIndexBounds.Rec
