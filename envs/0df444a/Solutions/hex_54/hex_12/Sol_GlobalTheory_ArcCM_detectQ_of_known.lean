-- Prove2me | solution 1 for GlobalTheory.ArcCM.detectQ_of_known
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:57:58.234485+00:00
-- url     : https://prove2.me/submissions/fa4509f6-1d1f-4fdf-8fa3-1f7ff447105c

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
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_ArcCM_lowExponentBound_pos_below_last_index
import Theorems.hex_b3.hex_fb.Thm_GlobalTheory_ArcCM_absA_add_le_size
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_ArcCM_exists_dataX_discr_absNorm
import Theorems.hex_e0.hex_29.Thm_GlobalTheory_ArcCM_modelsAt_of_good_level
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_60.hex_c5.Thm_GlobalTheory_T_exists_familyMember_functional_ne_zero
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_T_mem_forms_low_coeffs_vanish_iff_fourierJacobi
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : Known → ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ), GlobalTheory.RunIn.GamAt T → InR D j → j < D.R.m → 3 ≤ D.R.r → 0 < Tt → 0 < cc → DetectQ h j ka CR Tt cc := by
  intro hK D T h j ka CR Tt cc hG hj hjm hr hT hc F hF
  have hP : FactPrincipalDatum := Formalism.IndefR.Fin.factPrincipalDatum
  obtain ⟨hS, hM⟩ := GlobalTheory.T.mem_forms_low_coeffs_vanish_iff_fourierJacobi D T h j ka CR Tt cc hj hjm F
  rw [hM]
  intro k
  by_contra hk
  obtain ⟨Xx, hX, hg, hNA, hNC, hLa⟩ := exists_dataX_discr_absNorm hP D T h hG j hj T.σ₀ T.good_σ₀ k
  obtain ⟨hgood, hA, -, -, -, -, hJ⟩ := GlobalTheory.PinNum.numerics_of_pins D T.Q h.pins
  obtain ⟨hpq, hr1, -⟩ := hJ j hj
  have hmod : ModelsAt (T.Q.Xo j) T.Q.c :=
    modelsAt_of_good_level hK _ _ (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c (by omega) hgood
  have hFC : F.1 ∈ T.C j ka := F.2.1
  have hw := absA_add_le_size T h.pins hj ka
  obtain ⟨K₁, i1, i2, i3, d, hd, hne⟩ := GlobalTheory.T.exists_familyMember_functional_ne_zero hK D.host.E T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c D.R.r
    (Formalism.L2.PjFree.Unf.ofPj (T.U j T.σ₀)) k Xx hX D.host.AA (wtA ka) ka.n (WeightFamilies.c1 D CR Tt cc j) (ka.size + D.R.r)
    hmod (h.unf j hj T.σ₀ T.good_σ₀) hA hr (hG j hj T.σ₀ T.good_σ₀) (dom_wtA ka)
    (h.chiTriv j hj T.σ₀ T.good_σ₀ _ _ (dom_wtA ka)) (AA_ne_zero hP D) hLa hg (lowExponentBound_pos_below_last_index D CR hjm hT hc)
    (by linarith) F.1 (cusp_le_sec _ _ (T.U j) _ _ hFC) hS hk
  have hMg : T.Q.l.M = D.host.g 0 * D.host.g 1 := h.pins.2.1.1
  have hq : (T.Q.Dw j).q = (D.R.sigW j).2 := (h.pins.2.2.2 j hj).2.1
  rw [hMg, hNA, hNC, hq] at hd
  exact hne (hF K₁ d hd)
end GlobalTheory.ArcCM
