-- Prove2me | solution 1 for GlobalTheory.DoubleCosetMeasure.bigCell_mem_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:43.781076+00:00
-- url     : https://prove2.me/submissions/d9416e88-1ad9-4e53-aa83-28e1be88ba15

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstantStatement
import Definitions.hex_7d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstantStatement
import Definitions.hex_64.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEq
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x9_invM_meas
import Theorems.hex_9f.hex_ff.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_herm_bigCell
import Theorems.hex_f8.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_invM_meas
import Theorems.hex_b1.hex_9e.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mulM_meas
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_meas
import Theorems.hex_b3.hex_27.Thm_Formalism_QuantumDeterminants_bigCellMem
import Theorems.hex_f9.hex_f4.Thm_Formalism_QuantumDeterminants_bigCellMinors
import Theorems.hex_0e.hex_c5.Thm_Formalism_QuantumDeterminants_gFactor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal NNReal
open GlobalTheory GlobalTheory.DoubleCosetMeasure
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RankOneEmbeddings
variable {k r : ℕ}
attribute [local fun_prop] In.mulM_meas R1.invM_meas In.sgF_meas
namespace GlobalTheory.DoubleCosetMeasure
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hz : inWb k r z) (hz' : inWb k r z') (hs : IsSection k r z z' μsec) {c : Fin r → ℂ} {ζ : ℂ}
    (hc : ∀ a, c a ≠ 0) (hζ : ζ ∈ R1.Om k r z z') : bigCell k r c (μsec ζ) ∈ Greg k r z z' := by
  have hsec := hs.2 ζ hζ
  have hmin := bigCellMinors k r z z' c (μsec ζ) hz hz'
  have hD : ∀ l : Fin (r + 2), l.val ≤ r → Dmin k r z z' (bigCell k r c (μsec ζ)) l ≠ 0 := by
    intro l hl
    have h := hmin.1 ⟨l.val, by omega⟩
    have hl' : (⟨(⟨l.val, by omega⟩ : Fin (r + 1)).val, by omega⟩ : Fin (r + 2)) = l := Fin.ext rfl
    rw [← hl', h]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hc a
  refine ⟨bigCellMem k r c _ hc hsec.1, hD, ?_⟩
  have h0 := hD ⟨r, by omega⟩ le_rfl
  have h1 := hmin.2.2 hc
  rw [BigCellHermitian.herm_bigCell _ _ hz hz', hsec.2] at h1
  rw [gFactor k r z z' _ h0]
  unfold GGf
  rw [h1]
  have h2 : Tz k r z * Tz k r z' < Complex.normSq ζ := hζ
  exact mul_ne_zero (Complex.normSq_pos.2 h0).ne' (sub_pos.2 h2).ne'
end GlobalTheory.DoubleCosetMeasure
