-- Prove2me | solution 1 for GlobalTheory.ArcCM.absA_add_le_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:51.737484+00:00
-- url     : https://prove2.me/submissions/6ef4ed05-12f7-4210-b582-2d1e1bc8fb59

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_16.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbsNormHalfDifferentDvdDiscr
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemFormsLowCoeffsVanishIffFourierJacobiStatement
import Definitions.hex_15.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFamilyMemberFunctionalNeZeroStatement
import Definitions.hex_73.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ModelsAtOfGoodLevel
import Definitions.hex_80.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficients
import Theorems.hex_7f.hex_fa.Thm_GlobalTheory_ArcCM_absA_wtA_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM
namespace GlobalTheory.ArcCM
theorem _root_.solution {D : D7} (T : Core D) (hp : T.Q.Pins) {j : ℕ} (hj : InR D j) (ka : WeightFamilies.Wt D j) :
    (GlobalTheory.ArcCM.absA (T.Q.Dw j) (wtA ka) : ℝ) + (fdeg D.host.E : ℝ) * ka.n ≤ ka.size := by
  obtain ⟨-, -, -, -, -, hfin, hJ⟩ := GlobalTheory.PinNum.numerics_of_pins D T.Q hp
  have hr : (1 : ℝ) ≤ D.R.r := by exact_mod_cast (hJ j hj).2.1
  have hfd : fdeg D.host.E = D.R.f := by
    unfold fdeg
    omega
  have ha := absA_wtA_eq T j (hp.2.2.2 j hj) hp.1 ka
  have hm : (1 : ℝ) ≤ ((max (D.R.sigW j).2 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have h1 : (1 : ℝ) ≤ ((max (D.R.sigW j).2 1 : ℕ) : ℝ) * D.R.r := one_le_mul_of_one_le_of_one_le hm hr
  have h2 : (0 : ℝ) ≤ (D.R.f : ℝ) * ka.n := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  rw [ha, hfd]
  unfold WeightFamilies.Wt.size
  push_cast at h3 ⊢
  nlinarith
end GlobalTheory.ArcCM
