-- Prove2me | solution 1 for GlobalTheory.StdInfChar.exists_lieSet_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:43.855163+00:00
-- url     : https://prove2.me/submissions/427ee215-872a-4685-875d-f3c913a8cf5a

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_d5.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorPowUpperVanishHolds
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactor
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.StdInfChar
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ) :
    ∃ X₁ ∈ lieSet ε, ∃ X₂ ∈ lieSet ε, Y = X₁ + Complex.I • X₂ := by
  have hJ := Jm_mul_self ε
  have hJ' : ∀ B : Matrix (Fin n) (Fin n) ℂ, Jm ε * (Jm ε * B) = B := fun B => by
    rw [← mul_assoc, hJ, one_mul]
  refine ⟨(1 / 2 : ℂ) • (Y - Jm ε * Yᴴ * Jm ε), ?_, (-Complex.I / 2) • (Y + Jm ε * Yᴴ * Jm ε), ?_, ?_⟩
  · change _ᴴ * Jm ε + Jm ε * _ = 0
    simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, Jm_conjTranspose,
      conjTranspose_conjTranspose, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc, hJ, hJ', mul_one]
    have : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [this]
    module
  · change _ᴴ * Jm ε + Jm ε * _ = 0
    simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, Jm_conjTranspose,
      conjTranspose_conjTranspose, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, hJ, hJ', mul_one]
    have : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp
    rw [this]
    module
  · rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
    module
