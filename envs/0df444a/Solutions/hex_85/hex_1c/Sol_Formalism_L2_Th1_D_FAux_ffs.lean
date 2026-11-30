-- Prove2me | solution 1 for Formalism.L2.Th1.D.FAux.ffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:12.056678+00:00
-- url     : https://prove2.me/submissions/b711d52a-dd0e-4138-b7a5-aed1028adb3a

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_d3.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementF
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Theorems.hex_0a.hex_35.Thm_Formalism_L2_Th1_D_FAux_cc_phFF
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_91.hex_4b.Thm_Formalism_L2_Th1_D_second_level_of_norm_holds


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
theorem _root_.solution (hF1 : CurveExponentCoboundaryCocycle) (g2 g3 ε : MaximalUnramifiedExtension l) (hg2 : ‖g2‖ ≤ 1) (hg3 : ‖g3‖ ≤ 1)
    (hε : ‖ε‖ = 1) (hth : ∀ n, ‖PowerSeries.coeff n (thetaS l g2 g3 ε)‖ ≤ 1)
    (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (hσ : UnrOK (MaximalUnramifiedExtension l) l σ) (F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l))
    (hF : IsLawOfLog l F) (s2 : MaximalUnramifiedExtension l)
    (hN : ∀ α : MaximalUnramifiedExtension l, ‖α‖ = 1 → σ (σ α) = α → NormRel l σ (phFF l g2 g3 s2 ε) α) :
    F1 F (cob F (phFF l g2 g3 s2 ε)) ∧ F2 l σ (cob F (phFF l g2 g3 s2 ε)) ∧
      Simeq (MvPowerSeries.C (2 : MaximalUnramifiedExtension l) * phFF l g2 g3 s2 ε)
        (MvPowerSeries.subst (fun _ : Fin 2 => (PowerSeries.X : PowerSeries (MaximalUnramifiedExtension l)))
          (cob F (phFF l g2 g3 s2 ε))) := by
  have h1 := hF1 (MaximalUnramifiedExtension l) l hσ.1 hσ.2.1 hσ.2.2.1 F hF g2 g3 s2 ε hg2 hg3 hε hth
  have h2 := second_level_of_norm_holds (MaximalUnramifiedExtension l) l σ hσ F hF _ (cc_phFF hσ.1.two_le g2 g3 s2 ε) h1 hN
  exact ⟨h1, h2.1, h2.2.2⟩
end Formalism.L2.Th1.D.FAux
