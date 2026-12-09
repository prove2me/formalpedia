-- Prove2me | solution 1 for Formalism.L2.KerInert.ReBase.k1ThetaAllBases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:04:18.242609+00:00
-- url     : https://prove2.me/submissions/bb40a4ac-b9a5-4bd0-a382-b5bc347341e9

import Definitions.hex_4a.hex_35.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementReBase
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Definitions.hex_80.hex_22.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KappaSelfDualFourthPowerLattice
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Theorems.hex_66.hex_a1.Thm_Formalism_L2_KerInert_ReBase_theta_change_of_base
import Theorems.hex_0a.hex_1e.Thm_Formalism_L2_KerInert_ReBase_stdLat_congr
import Theorems.hex_f5.hex_14.Thm_Formalism_L2_KerInert_ReBase_isLTNorm_congr
import Theorems.hex_f2.hex_89.Thm_Formalism_L2_KerInert_ReBase_stdData_congr
import Theorems.hex_e8.hex_b0.Thm_Formalism_L2_KerInert_Kap_K1_theta_inert_prime
import Theorems.hex_50.hex_e1.Thm_Formalism_L2_Ker_Base_half_not_mem
import Theorems.hex_e4.hex_b1.Thm_Formalism_L2_Ker_KS_hOne_congr
import Theorems.hex_02.hex_81.Thm_Formalism_L2_Ker_KS_stdH_congr
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_36.hex_97.Thm_PI_TwoDivisibility_half_not_mem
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
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.L2.Ker
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat pow4 imgLat relIdx StdData Th alphaQ kernel4 tens4 stdChar)
open Formalism.L2.Th1.Top (IsLTNorm)
open Formalism.L2.KerInert.ReBase
namespace Formalism.L2.KerInert.ReBase
theorem _root_.solution : FirstKernelThetaAllBases := by
  intro D cc δ B hcc hδ l _ h5 hj ι
  obtain ⟨a₀, g, b₀, c₀, ha, hd, hl, B', hcm, -, hIs, hlat, -, -, -, hω, -, hth⟩ := theta_change_of_base D cc δ B hcc
  have h : B.L.lattice = B'.L.lattice := hlat.symm
  have hω' : (B.ω₀ - B'.ω₀) / 2 ∈ B'.L.lattice := h ▸ hω
  obtain ⟨G, hS, hidx, hK⟩ := Kap.K1_theta_inert_prime D cc δ B' hcc hδ a₀ b₀ c₀ ha hd _ hl hcm hIs l h5 hj ι
  refine ⟨G, ?_, ?_, ?_⟩
  · have hS' := hS
    rw [← KS.hOne_congr h, ← KS.stdH_congr h] at hS'
    exact stdData_congr h hω' (Base.half_not_mem B) hS'
  · rw [stdLat_congr h]; exact hidx
  · intro g2 g3 ε s2 hN hg2 hg3 hD hε hth' t N hN0 hlN hNt σ γ B'' hF
    have := hK g2 g3 ε s2 ((isLTNorm_congr h l ι g2 g3 s2 ε).1 hN) hg2 hg3 hD hε hth' t N hN0 hlN hNt σ γ B'' hF
    rw [← KS.hOne_congr h, hth] at this
    exact this
end Formalism.L2.KerInert.ReBase
