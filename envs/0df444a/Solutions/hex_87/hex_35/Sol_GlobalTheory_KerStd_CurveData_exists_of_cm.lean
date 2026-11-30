-- Prove2me | solution 1 for GlobalTheory.KerStd.CurveData.exists_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:27:41.716195+00:00
-- url     : https://prove2.me/submissions/9aa293c8-9c8a-490b-b592-63345544d7ef

import Mathlib
import Definitions.hex_7d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementE
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_ed.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_IsHypPair
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Theorems.hex_b6.hex_47.Thm_Formalism_L2_Th1_D_FAux_model
import Theorems.hex_cc.hex_e8.Thm_Formalism_L2_Th1_D_fieldDataCM
import Theorems.hex_31.hex_2e.Thm_Formalism_L2_Th1_D_nrcmOfCM4
import Theorems.hex_10.hex_34.Thm_Formalism_L2_Th1_F_iotaExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (thetaS phFF NormRel)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog at1 lgF)
open GlobalTheory GlobalTheory.KerStd
namespace GlobalTheory.KerStd
namespace CurveData
theorem _root_.solution (h2 : Formalism.L2.Th1.CM.CM2) (h3 : Formalism.L2.Th1.CM.CM3) (h4 : Formalism.L2.Th1.CM.CM4)
    (d : ℕ) (L : PeriodPair) (hsq : Squarefree d) (hd4 : d % 4 = 3)
    (hcm : Formalism.L2.Th1.CM.HasCMBy d L)
    (l : ℕ) [Fact l.Prime] (h5 : 5 ≤ l) (hd : ¬ l ∣ d) (hin : ¬ ∃ a : ZMod l, a ^ 2 = -((d : ℕ) : ZMod l)) :
    ∃ (g2 g3 s2 ε : MaximalUnramifiedExtension l) (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)),
      CurveData l g2 g3 s2 ε σ F ∧ ‖(g2 : ℂ_[l]) ^ 3 - 27 * (g3 : ℂ_[l]) ^ 2‖ = 1 := by
  obtain ⟨ι⟩ := Formalism.L2.Th1.F.iotaExists l
  obtain ⟨g2, g3, ε, hg, hε, hth⟩ := Formalism.L2.Th1.D.FAux.model l h2 h3 d L hsq hd4 hcm h5 hd hin ι
  obtain ⟨s2, -, -, hN⟩ := Formalism.L2.Th1.D.nrcmOfCM4 h4 d L hsq hd4 hcm l h5 hd hin ι g2 g3 ε hg hε hth
  obtain ⟨σ, hσ, ⟨F, hF⟩, -⟩ := Formalism.L2.Th1.D.fieldDataCM l h5
  exact ⟨g2, g3, s2, ε, σ, F, ⟨h5, hg.2.2.1, hg.2.2.2.1, hε, hth, hσ, hF, hN σ hσ⟩, hg.2.2.2.2.1⟩
end CurveData
end GlobalTheory.KerStd
