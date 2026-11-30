-- Prove2me | solution 1 for Formalism.L2.Th1.D.transport_norm_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:54:07.013198+00:00
-- url     : https://prove2.me/submissions/47ece9ab-61bd-44ad-901f-277ee5b71094

import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Theorems.hex_7b.hex_3b.Thm_Formalism_L2_Th1_D_TraceNormBounds_integral_of_ps
import Theorems.hex_a6.hex_8a.Thm_Formalism_L2_Th1_D_TraceNormBounds_sim_ps
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_d8.hex_a1.Thm_Formalism_L2_Th1_D_B4_simeq_sub_zero
import Theorems.hex_cd.hex_a0.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_add
import Theorems.hex_d7.hex_fc.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_symm
import Theorems.hex_e0.hex_b4.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_trans
import Theorems.hex_bc.hex_2e.Thm_Formalism_L2_Th1_D_Pair_isMul_mulF
import Theorems.hex_26.hex_80.Thm_Formalism_L2_Th1_D_Pair_ps_comp
import Theorems.hex_7b.hex_72.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_C_mul
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec
import Theorems.hex_56.hex_04.Thm_Formalism_L2_Th1_D_frobSq
import Theorems.hex_88.hex_1a.Thm_Formalism_L2_Th1_D_mulSpec
import Theorems.hex_68.hex_34.Thm_Formalism_L2_Th1_D_simeq_fixed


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog frobVar)
open MvPowerSeries
open TraceNormBounds
namespace Formalism.L2.Th1.D
theorem _root_.solution : TransportNorm := by
  intro K _ _ _ l σ hU θ phE ph eE α hθ hθi heE hα hσα hcomm hE hsim
  have hl : 2 ≤ l := hU.1.two_le
  have hmul : IsMul l α (mulS K l α) := Pair.isMul_mulF expSpec hl α
  have he0 : PowerSeries.constantCoeff (mulS K l α) = 0 := hmul.1
  have hei : ∀ n, ‖PowerSeries.coeff n (mulS K l α)‖ ≤ 1 :=
    (mulSpec K l σ hU α).2.2 hα hσα _ hmul
  have hN1 : ‖α * σ α‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hα (norm_nonneg _) ((frobSq K l σ hU).2 α hα)
  have hNf : σ (α * σ α) = α * σ α := by rw [map_mul, hσα, mul_comm]
  have hlam : Simeq ((ph - PowerSeries.subst θ phE : PowerSeries K) : MvPowerSeries Unit K) 0 :=
    B4.simeq_sub_zero hsim
  have hs_e : PowerSeries.HasSubst (mulS K l α) := PowerSeries.HasSubst.of_constantCoeff_zero' he0
  have h1 : Simeq (PowerSeries.subst (mulS K l α) (ph - PowerSeries.subst θ phE : PowerSeries K) :
      MvPowerSeries Unit K) (MvPowerSeries.C (α * σ α) * (ph - PowerSeries.subst θ phE)) :=
    InverseCommuting.sim_trans (sim_ps he0 (integral_of_ps hei) hlam)
      (InverseCommuting.sim_symm (simeq_fixed K l σ hU Unit _ _ hN1 hNf hlam))
  have h2 : Simeq (PowerSeries.subst (mulS K l α) (PowerSeries.subst θ phE : PowerSeries K) :
      MvPowerSeries Unit K) (MvPowerSeries.C (α * σ α) * PowerSeries.subst θ phE) := by
    have h := (Formalism.InvariantFactorPaths.G7.Top.simeqRules K Unit).2.2.2.2 Unit _ _ (fun _ : Unit => θ)
      (fun _ => hθ) (fun _ => integral_of_ps hθi) hE
    rw [TorusDerivation.subst_C_mul (hasSubst_of_constantCoeff_zero fun _ => hθ)] at h
    have e1 : (PowerSeries.subst (mulS K l α) (PowerSeries.subst θ phE : PowerSeries K) :
        MvPowerSeries Unit K) = MvPowerSeries.subst (fun _ : Unit => θ)
          (PowerSeries.subst eE phE : MvPowerSeries Unit K) := by
      rw [← Pair.ps_comp he0 hθ, hcomm, Pair.ps_comp hθ heE]
      rfl
    rw [e1]
    exact h
  have h := InverseCommuting.sim_add h1 h2
  unfold NormRel
  have e : ph = (ph - PowerSeries.subst θ phE) + PowerSeries.subst θ phE := by ring
  rw [← PowerSeries.subst_add hs_e, ← mul_add, ← e] at h
  exact h
end Formalism.L2.Th1.D
