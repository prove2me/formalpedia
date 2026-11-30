-- Prove2me | solution 1 for Formalism.L2.Th1.D.EAux.integral_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:35:09.353357+00:00
-- url     : https://prove2.me/submissions/94a825fb-d122-4732-aad3-4f9217780231

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_7d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementE
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_cc.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_LubinTateLogIsArtinHasse
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp BHyp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog BetaHyp)
open Formalism.L2.Th1.A (shortW logSer expSer fgl wpReg iSer xS IntModel)
open Formalism.L2.Th1.B (fLog lU sigS phO)
open EAux
open Formalism.L2.Th1.D.EAux
namespace Formalism.L2.Th1.D.EAux
theorem _root_.solution {K : Type} [NormedField K] {ε : K} (hε : ‖ε‖ = 1) {θ : PowerSeries K}
    (hθ : ∀ n, ‖PowerSeries.coeff n θ‖ ≤ 1) :
    Integral (ι := Unit) (PowerSeries.C ε⁻¹ * lU θ) := by
  intro n
  have hn : n = Finsupp.single () (n ()) := by
    ext
    simp
  have e : MvPowerSeries.coeff n (PowerSeries.C ε⁻¹ * lU θ) =
      ε⁻¹ * PowerSeries.coeff (n () + 1) θ := by
    conv_lhs => rw [hn]
    change PowerSeries.coeff (n ()) (PowerSeries.C ε⁻¹ * lU θ) = _
    rw [PowerSeries.coeff_C_mul, lU, PowerSeries.coeff_mk]
  rw [e, norm_mul, norm_inv, hε, inv_one, one_mul]
  exact hθ _
end Formalism.L2.Th1.D.EAux
