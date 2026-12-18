-- Prove2me | solution 1 for GlobalTheory.CompProport.proport_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:58:35.528697+00:00
-- url     : https://prove2.me/submissions/e444d3f7-9f78-4f45-bc07-e6dd5e580fef

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRestrIsoTens
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_0f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefLineBundleWeightGapStatement
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsExtendVanishCompactifiedFlagSpaceStatement
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIntegralFlagModelOfSmoothCoefficientFiel
import Definitions.hex_f7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushInvertibleOfHasTheta
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFibrewiseNonvanishingThetaSectionOfSmoothMode
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoExponentDivisorPullbackFlagCoverStatement
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierCompl
import Theorems.hex_a9.hex_3d.Thm_GlobalTheory_CompProport_vZero_eq_covol
import Theorems.hex_29.hex_24.Thm_Formalism_F_covol_pos
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_CompHt_strictAnti_stdWt
import Theorems.hex_f6.hex_ef.Thm_GlobalTheory_CompHt_vdm_pos
import Theorems.hex_bd.hex_ab.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_surjective
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open Filter
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompProport
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegCmp
open GlobalTheory.Toroidal (genBd HasToricChart)
namespace GlobalTheory.CompProport
theorem _root_.solution (hP : Hypotheses₂) (hN : GlobalTheory.Published.NefNumerics)
    (hL : GlobalTheory.Published.SemiAbelianLieSeminegative) {D : D7} {T : Core D} {j : ℕ} {Y : Deep T j} {e : ℕ} {o : ℝ}
    (hY : Y.Good e o) (hf : 2 < Module.finrank ℚ D.host.E / 2) (TF : TorFlag Y.d.Xo₂ Y.d.c₂)
    (hc : ∀ x ∈ genBd TF.Y, HasToricChart TF.Y x) : Proport Y.U ∧ ∀ Z, 0 < CompHt.vZero Y.U Z := by
  obtain ⟨h, q, -, hv⟩ := vZero_eq_covol hP hN hL hY hf TF hc (σ := Y.d.c₂.F.val.toRingHom) rfl
  refine ⟨h, fun Z => ?_⟩
  obtain ⟨k, rfl⟩ := q.surjective Z
  rw [hv]
  exact div_pos (mul_pos (GlobalTheory.TrueCx.covol_pos _) (by positivity)) (Int.cast_pos.2 (CompHt.vdm_pos CompHt.strictAnti_stdWt))
end GlobalTheory.CompProport
