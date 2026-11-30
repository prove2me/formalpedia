-- Prove2me | solution 1 for Formalism.L2.Th1.D.FAux.model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:17:41.574428+00:00
-- url     : https://prove2.me/submissions/dc8912a2-1b14-4c7e-9b87-36c01b2ace17

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_d3.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementF
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Theorems.hex_14.hex_78.Thm_P2M_RH_Formalism_L2_Th1_D_lubin_tate_log_is_artin_hasse_de1a286784e651ea
import Theorems.hex_df.hex_c7.Thm_Formalism_L2_Th1_D_FAux_thetaS_map
import Theorems.hex_ed.hex_6e.Thm_Formalism_L2_Th1_D_FAux_norm_coe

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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension cW wpNum wpDen uSer)
open Formalism.L2.Th1.D.FAux
variable (l : ℕ) [hl : Fact l.Prime]
namespace Formalism.L2.Th1.D.FAux
theorem _root_.solution (h2 : Formalism.L2.Th1.CM.CM2) (h3 : Formalism.L2.Th1.CM.CM3) (dK : ℕ) (L : PeriodPair)
    (hsq : Squarefree dK) (h4 : dK % 4 = 3) (hcm : Formalism.L2.Th1.CM.HasCMBy dK L) (h5 : 5 ≤ l)
    (hd : ¬ l ∣ dK) (hin : ¬ ∃ a : ZMod l, a ^ 2 = -(dK : ZMod l)) (ι : ℂ ≃+* ℂ_[l]) :
    ∃ g2 g3 ε : MaximalUnramifiedExtension l, Formalism.L2.Th1.CM.IsGoodModel l L ι g2 g3 ∧ ‖ε‖ = 1 ∧
      (∀ n, ‖PowerSeries.coeff n (thetaS l g2 g3 ε)‖ ≤ 1) := by
  obtain ⟨g2, g3, hg⟩ := h2 dK L hsq h4 hcm l h5 hd ι
  obtain ⟨ε, hε, hε1, hc⟩ := h3 dK L hsq h4 hcm l h5 hd hin ι g2 g3 hg
  refine ⟨⟨g2, hg.1⟩, ⟨g3, hg.2.1⟩, ⟨ε, hε⟩, hg, hε1, fun n => ?_⟩
  have hm := thetaS_map (MaximalUnramifiedExtension l).subtype (l := l) (by omega) ⟨g2, hg.1⟩ ⟨g3, hg.2.1⟩ ⟨ε, hε⟩
  have hn := (hc n).2
  rw [lubin_tate_log_is_artin_hasse ℂ_[l] l (by omega)] at hn
  rw [← norm_coe, ← PowerSeries.coeff_map, hm]
  exact hn
end Formalism.L2.Th1.D.FAux
