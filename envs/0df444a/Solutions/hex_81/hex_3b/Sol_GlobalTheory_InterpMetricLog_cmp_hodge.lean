-- Prove2me | solution 1 for GlobalTheory.InterpMetricLog.cmp_hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:46:18.739105+00:00
-- url     : https://prove2.me/submissions/712158af-489f-4e02-9a1c-1dd101d74636

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowth
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f4.hex_26.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_gram_posDef
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_b2.hex_2c.Thm_GlobalTheory_GradedCompare_psd_of_quad
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_LieMet_IsBlockMetric_gram_posDef
import Theorems.hex_4c.hex_31.Thm_GlobalTheory_Mean4O_Setup_Core_exp_le_r
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_posDef
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c5.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_gram_posDef
import Theorems.hex_88.hex_1d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gram_posDef
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open AlgebraicGeometry CategoryTheory Matrix GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.GradedCompare
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.InterpMetricLog
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.InterpMetricLog
theorem _root_.solution (x : ToroidalCompactificationData s) {C : ℝ} (hC : x.IsMuExp C) (σ : κ.c.F →+* ℂ) (y : CxPts (genStr s.T.Z) σ)
    (hy : ¬ LiesIn y (genBd s.T.Z)) (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (τ : D.host.E →+* ℂ) :
    Cmp (x.r σ y ^ C) ((x.eigMet σ).gram y g τ) ((x.hodge σ).gram y g τ) := by
  have hr0 : 0 < x.r σ y := (Real.exp_pos 1).trans_le (x.exp_le_r σ y)
  refine ⟨psd_of_quad (x.gram_posDef g τ) ((x.hodge σ).pos y g τ) fun v => ?_,
    psd_of_quad ((x.hodge σ).pos y g τ) (x.gram_posDef g τ) fun v => (hC.2 σ y hy g τ v).2⟩
  have h1 := (hC.2 σ y hy g τ v).1
  have e : x.r σ y ^ C * x.r σ y ^ (-C) = 1 := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have hp : 0 ≤ x.r σ y ^ C := (Real.rpow_pos_of_pos hr0 _).le
  calc (star v ⬝ᵥ (x.eigMet σ).gram y g τ *ᵥ v).re
      = x.r σ y ^ C * (x.r σ y ^ (-C) * (star v ⬝ᵥ x.gram y g τ *ᵥ v).re) := by rw [← mul_assoc, e, one_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hp
end GlobalTheory.InterpMetricLog
