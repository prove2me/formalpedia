-- Prove2me | solution 1 for GlobalTheory.AmpNorm.haar_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:31:21.400481+00:00
-- url     : https://prove2.me/submissions/323ce336-8889-45cd-a24e-e2c38ba8201d

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsFunctional
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSides
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingUniformConstant
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Definitions.hex_e6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionEqScalarSqNormalisedBesselTorusCon
import Definitions.hex_e6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsType
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformBesselConstant
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AmpNorm
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
variable {k r : ℕ}
namespace GlobalTheory.AmpNorm
theorem _root_.solution {U : Set (B.Mat k r)} {μ : Measure (Mt k r)} (h : B.IsHaarOn U μ) {x : ℝ} (hx : 0 < x) :
    B.IsHaarOn U (ENNReal.ofReal x • μ) where
  conc := by rw [Measure.smul_apply, h.conc, smul_zero]
  left a ha := by rw [Measure.map_smul, h.left a ha]
  right a ha := by rw [Measure.map_smul, h.right a ha]
  finite_compact K hK := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.finite_compact K hK)
  ne_zero h0 := h.ne_zero <| by
    have h1 := Measure.measure_univ_eq_zero.2 h0
    rw [Measure.smul_apply, smul_eq_mul] at h1
    exact Measure.measure_univ_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (ENNReal.ofReal_pos.2 hx).ne')
end GlobalTheory.AmpNorm
