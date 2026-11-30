-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.lemma_M_prime_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:06:01.442378+00:00
-- url     : https://prove2.me/submissions/815e65bb-6226-4495-a2a9-e659e37005a9

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_d5.hex_fb.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_MMv_le
import Theorems.hex_7a.hex_58.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_rpow_le_of_exp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_be.hex_77.Thm_Formalism_MainNotions_BridgeLemma_std_b_gt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.MainNotions.UniformConstantsAndStatements ValuativeRel IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (hWe : LocalBesselAndTopKernel.AdmittedWeylDimension) {large₂ : SizeData₂ D} {h : LargenessConstants} {C Cb Ce CS : ℝ}
    (hS : UnitaryVolumeMass.stSchur D large₂ h.C' h.Cl h.Cg h.cb h.Cu h.cT h.CT h.C0 0 CS) (hM : MainCount D large₂ h C Cb Ce)
    (hle : CS + Cb ≤ C) : adm8 D large₂ h C Ce := by
  intro hH u u'
  obtain ⟨cInf, constP, dens, p1, p2, p3, p4, p5, p6, pK⟩ := hM hH u u'
  refine ⟨cInf, constP, dens, p1, p2, p3, p4, p5, p6, fun θ hθ W hW A hA hdeg μsec hsec => ?_⟩
  have hH0 : Cnt.Hyp0 D large₂ h.C' h.Cl h.Cg h.cb h.Cu h.cT h.CT h.C0 := ⟨hH.2.1, hH.1, hH.2.2⟩
  have hb0 : 0 < large₂.sc.b := by unfold Scale.b; positivity
  have hb1 : 1 ≤ large₂.sc.b := (BridgeLemma.std_b_gt D large₂).le
  set f := Fintype.card D.what₂.Tau with hf
  set m2 : ℝ := (D.R.m : ℝ) ^ 2 with hm2
  set X : ℝ := (1 + eSum D Ce) * ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar with hX
  set G := ENNReal.ofReal (gaG D * (cInf * ∏' p, constP p)) with hG
  have hprod : ∏ τ, MMv D u u' (A τ) (μsec τ) ≤
      ∏ τ, (ENNReal.ofReal (θ ^ 2) * (ENNReal.ofReal (schurB D u u' τ) * ENNReal.ofReal (large₂.sc.b ^ (CS * m2)))) :=
    Finset.prod_le_prod' fun τ _ => MMv_le hWe hS hH0 hθ (hW τ) (hA τ) (hdeg τ) (hsec τ)
  have hsplit : ∏ τ, (ENNReal.ofReal (θ ^ 2) * (ENNReal.ofReal (schurB D u u' τ) * ENNReal.ofReal (large₂.sc.b ^ (CS * m2)))) =
      ENNReal.ofReal (θ ^ (2 * f)) * ENNReal.ofReal (large₂.sc.b ^ (CS * m2 * (f : ℝ))) *
        ∏ τ, ENNReal.ofReal (schurB D u u' τ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      ← hf, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
      ← Real.rpow_natCast (large₂.sc.b ^ (CS * m2)), ← Real.rpow_mul hb0.le]
    ring
  calc G * ∏ τ, MMv D u u' (A τ) (μsec τ)
      ≤ G * (ENNReal.ofReal (θ ^ (2 * f)) * ENNReal.ofReal (large₂.sc.b ^ (CS * m2 * (f : ℝ))) *
          ∏ τ, ENNReal.ofReal (schurB D u u' τ)) := by rw [← hsplit]; exact mul_le_mul_of_nonneg_left hprod zero_le
    _ = ENNReal.ofReal (θ ^ (2 * f)) * ENNReal.ofReal (large₂.sc.b ^ (CS * m2 * (f : ℝ))) *
          (G * ∏ τ, ENNReal.ofReal (schurB D u u' τ)) := by ring
    _ ≤ ENNReal.ofReal (θ ^ (2 * f)) * ENNReal.ofReal (large₂.sc.b ^ (CS * m2 * (f : ℝ))) *
          ENNReal.ofReal (large₂.sc.b ^ (Cb * m2 * (f : ℝ)) * X) := mul_le_mul_of_nonneg_left pK zero_le
    _ = ENNReal.ofReal (θ ^ (2 * f) * large₂.sc.b ^ ((CS + Cb) * m2 * (f : ℝ)) * X) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (CS + Cb) * m2 * (f : ℝ) = CS * m2 * f + Cb * m2 * f by ring, Real.rpow_add hb0]
        ring
    _ ≤ ENNReal.ofReal (θ ^ (2 * f) * large₂.sc.b ^ (C * m2 * (f : ℝ)) * X) := by
        rcases le_or_gt 0 X with hX0 | hX0
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hX0)
          refine mul_le_mul_of_nonneg_left (rpow_le_of_exp hb1 ?_) (by positivity)
          have : 0 ≤ m2 * (f : ℝ) := by positivity
          nlinarith
        · rw [ENNReal.ofReal_of_nonpos]
          · exact zero_le
          · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hX0.le
end Formalism.MainNotions.SchurRelationsDiscreteSeries
