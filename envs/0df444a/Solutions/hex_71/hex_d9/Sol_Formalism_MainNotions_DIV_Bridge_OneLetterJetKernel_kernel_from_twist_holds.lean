-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.kernel_from_twist_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:27:11.182892+00:00
-- url     : https://prove2.me/submissions/d14e1936-7713-4af9-822b-0261f086f8eb

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_e9.hex_13.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetLogG_eq_entLog
import Theorems.hex_ba.hex_5b.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_jetLogG
import Theorems.hex_f9.hex_7a.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_CX
import Theorems.hex_fa.hex_b9.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_beSum_eq
import Theorems.hex_15.hex_27.Thm_Formalism_DworkPowerSeriesWeights_OrbMul_thetaZ_eq
import Theorems.hex_df.hex_4a.Thm_Formalism_DworkPowerSeriesWeights_generalized_log_inverse
import Theorems.hex_58.hex_3c.Thm_Formalism_DworkPowerSeriesWeights_logarithm_weight_comparison
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution : KernelFromExponentialTwist := by
  intro L ep be hep hB0
  classical
  obtain ⟨sg, hsg, U, hU, hTh⟩ := hB0
  obtain ⟨g, hg0, hg, -⟩ := generalized_log_inverse.{0, 0} ℂ_[L.l] L.l (Fact.out)
    (ZV L.d L.N0 L.N1) (fun y => (y.1 - 2, y.2.1, y.2.2))
  have hent := (logarithm_weight_comparison.{0} ℂ_[L.l] L.l L.d L.N0 L.N1).2.1
  have hg' : ∀ y, MvPowerSeries.subst g (entLog (K := ℂ_[L.l]) L.l y) = MvPowerSeries.X y :=
    fun y => by rw [hent]; exact hg y
  refine ⟨g, U, sg, hg0, hg', hU, hsg, ?_⟩
  rw [OrbMul.thetaZ_eq]
  have hgs : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hlg := hasSubst_jetLogG L.l L.d (β := Fin L.N0 × Fin L.N1)
  set Φ := MvPowerSeries.subst (fun v : ZMod L.d × Fin L.N0 × Fin L.N1 =>
    MvPowerSeries.C ep * (MvPowerSeries.X v : MvPowerSeries (ZMod L.d × Fin L.N0 × Fin L.N1) ℂ_[L.l])) L.Th
    with hΦ
  have h1 : L.Tht ep = MvPowerSeries.subst (Formalism.BasicNotions.jetLogG L.l L.d (β := Fin L.N0 × Fin L.N1)) Φ := by
    unfold product_zeroth_first_parts.Loc.Tht
    rw [hΦ, MvPowerSeries.subst_comp_subst_apply (hasSubst_CX ep) hlg]
    congr 1
    funext v
    rw [MvPowerSeries.subst_mul hlg, MvPowerSeries.subst_C, MvPowerSeries.subst_X hlg]
  have hinv : ∀ F : MvPowerSeries (ZV L.d L.N0 L.N1) ℂ_[L.l],
      MvPowerSeries.subst g (MvPowerSeries.subst (Formalism.BasicNotions.jetLogG L.l L.d (β := Fin L.N0 × Fin L.N1)) F) = F := by
    intro F
    rw [MvPowerSeries.subst_comp_subst_apply hlg hgs]
    have : (fun v => MvPowerSeries.subst g (Formalism.BasicNotions.jetLogG L.l L.d (β := Fin L.N0 × Fin L.N1) v)) =
        (MvPowerSeries.X : ZV L.d L.N0 L.N1 → MvPowerSeries (ZV L.d L.N0 L.N1) ℂ_[L.l]) := by
      funext v
      rw [jetLogG_eq_entLog]
      exact hg' v
    rw [this, MvPowerSeries.subst_self]
    rfl
  have h2 := congrArg (MvPowerSeries.subst g) (h1.symm.trans hTh)
  rw [hinv, MvPowerSeries.subst_mul hgs, hinv] at h2
  rw [h2, beSum_eq]
  rfl
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
