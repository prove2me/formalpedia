-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameLocalizationLemmas.data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:45:59.668508+00:00
-- url     : https://prove2.me/submissions/1b84747c-2c63-4f14-bba1-18621258b726

import Definitions.hex_60.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementD
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_55.hex_b0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_ThmBGaussFreeOf
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_0b.hex_b4.Thm_Formalism_L2_Th1_F_cmPairHasCMBy
import Theorems.hex_58.hex_e2.Thm_Formalism_L2_Th1_F_hasCMByScale
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 TransInt
  opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH phC)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.L2.Th1.G (linSub toZ phSum betaPair)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
open Formalism.L2.Th1.GD.GramFrameLocalizationLemmas
namespace Formalism.L2.Th1.GD.GramFrameLocalizationLemmas
theorem _root_.solution {a₀ : ℕ} {b₀ c₀ : ℤ} {dK : ℕ} (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ) (hlam : lam ≠ 0)
    (hcm : CmOK a₀ b₀ c₀ dK) :
    Squarefree dK ∧ dK % 4 = 3 ∧ Formalism.L2.Th1.CM.HasCMBy dK (cmL a₀ b₀ dK ha hdK lam hlam) := by
  obtain ⟨h4, -, h8, hp⟩ := hcm

  have hb : Odd b₀ := by
    rcases Int.even_or_odd b₀ with ⟨k, hk⟩ | hk
    · exfalso
      subst hk
      have h4' : (dK : ℤ) = 4 * ((a₀ : ℤ) * c₀ - k * k) := by linear_combination (-1 : ℤ) * h4
      obtain ⟨m, hm⟩ : (4 : ℤ) ∣ (dK : ℤ) := ⟨_, h4'⟩
      omega
    · exact hk
  refine ⟨(Nat.prime_iff.mp hp).squarefree, by omega, ?_⟩
  exact Formalism.L2.Th1.F.hasCMByScale dK _ lam hlam
    (Formalism.L2.Th1.F.cmPairHasCMBy a₀ b₀ c₀ dK ha hdK h4 hb)
end Formalism.L2.Th1.GD.GramFrameLocalizationLemmas
