-- Prove2me | solution 1 for GlobalTheory.TwV.SPull.kerTh_eq_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:11:41.10102+00:00
-- url     : https://prove2.me/submissions/f67a562a-464d-45c5-958e-363d7470bf99

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryPeriodNeZeroAndLatticeLawsStatement
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelPosBadPrimesNoConjugatePairStatement
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticesTwoClassesAdmissibleStatement
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitaryStatement
import Definitions.hex_e9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeTranslateEqImageClassLatticeStatement
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumRationalTranslatesVsClassesStatement
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesHasReaderLevelStatement
import Definitions.hex_a0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConsecutiveClassesKernelEqKernelFunctionTransporStatement
import Definitions.hex_30.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaKernelFunctionAdelicPointsEqPullbackClassKe
import Theorems.hex_f9.hex_e2.Thm_GlobalTheory_TwV_SPull_kerTh_prop
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b9.hex_04.Thm_GlobalTheory_T_adelicDatum_rational_translates_vs_classes
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_T_consecutiveClassesKernel_eq_kernelFunction_transported
import Theorems.hex_47.hex_52.Thm_GlobalTheory_T_finiteDatum_level_pos_badPrimes_no_conjugate_pair
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_T_finiteDatum_pair_classes_has_level
import Theorems.hex_1b.hex_92.Thm_GlobalTheory_T_kernelEntry_period_ne_zero_and_lattice_laws
import Theorems.hex_fb.hex_37.Thm_GlobalTheory_T_kernelLattice_translate_eq_image_classLattice
import Theorems.hex_24.hex_e0.Thm_GlobalTheory_T_rationalIsometry_orthonormal_matrix_unitary
import Theorems.hex_44.hex_47.Thm_GlobalTheory_T_transportedLattices_two_classes_admissible
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_6e.hex_3b.Thm_GlobalTheory_TwU_KerMove_kerTh_move
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.SPull
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace GlobalTheory.TwV.SPull
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ Xi muT, AdLawAt A dtU a Xi muT → ∀ i (hi : i + 1 ≤ D.R.m) c c' (x : UA D i (Nat.le_of_succ_le hi)) (x' : UA D (i + 1) hi), ∀ γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)), ∀ γ' ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D (i + 1) hi), ∀ (κ : ((St i (Nat.le_of_succ_le hi)).K ((St i (Nat.le_of_succ_le hi)).chOf c)).lev.U) (κ' : ((St (i + 1) hi).K ((St (i + 1) hi).chOf c')).lev.U), x.1 = ratA D.host.F γ * ((St i (Nat.le_of_succ_le hi)).y c).1 * κ.1 → x'.1 = ratA D.host.F γ' * ((St (i + 1) hi).y c').1 * κ'.1 → ∀ z, muT (i + 1) (Matrix.GeneralLinearGroup.det κ'.1) * ((((St i (Nat.le_of_succ_le hi)).K ((St i (Nat.le_of_succ_le hi)).chOf c)).lev.chi κ : ℂˣ) : ℂ) * kerTh t.B t.χ (ssRec t u μ) (t.rd u μ).lev (latK D.sp (gramN D i (Nat.le_of_succ_le hi)) a x.1 ((St i (Nat.le_of_succ_le hi)).K ((St i (Nat.le_of_succ_le hi)).chOf c)).lev.Lb) (latK D.sp (gramN D (i + 1) hi) a x'.1 ((St (i + 1) hi).K ((St (i + 1) hi).chOf c')).lev.Lb) (Xi i hi ((St i (Nat.le_of_succ_le hi)).chOf c) ((St (i + 1) hi).chOf c') x x') z = muT (i + 1) (Matrix.GeneralLinearGroup.det κ.1) * ((((St (i + 1) hi).K ((St (i + 1) hi).chOf c')).lev.chi κ' : ℂˣ) : ℂ) * TaylorLogMetric.pull D t.B.tor (LinearMap.toMatrix' ((toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) (A.crd i (Nat.le_of_succ_le hi))).trans (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) γ)).toLinearMap) (LinearMap.toMatrix' ((toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) (A.crd (i + 1) hi)).trans (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) γ')).toLinearMap) ((t.rd u μ).Th t.seam t.amb i c c') z) := by
  intro D L hT Gi Gl Kc Y cX ex t u μ St A dtU a hP hA Xi muT law i hi c c' x x' γ hγ γ' hγ' κ κ' hx hx' z
  obtain ⟨hδ, hLat, hVec, hEq⟩ := GlobalTheory.T.kernelEntry_period_ne_zero_and_lattice_laws t
  obtain ⟨hl, hSS⟩ := GlobalTheory.T.finiteDatum_level_pos_badPrimes_no_conjugate_pair A dtU a hP hA
  have hu := GlobalTheory.T.rationalIsometry_orthonormal_matrix_unitary A dtU a hP hA i (Nat.le_of_succ_le hi) γ hγ
  have hu' := GlobalTheory.T.rationalIsometry_orthonormal_matrix_unitary A dtU a hP hA (i + 1) hi γ' hγ'
  have hN := GlobalTheory.T.kernelLattice_translate_eq_image_classLattice A dtU a hP hA i (Nat.le_of_succ_le hi) c x γ hγ κ hx
  have hN' := GlobalTheory.T.kernelLattice_translate_eq_image_classLattice A dtU a hP hA (i + 1) hi c' x' γ' hγ' κ' hx'
  have hd := GlobalTheory.T.adelicDatum_rational_translates_vs_classes A dtU a hP hA Xi muT law i hi c c' x x' γ hγ γ' hγ' κ κ' hx hx' hu'
  have hc := GlobalTheory.T.finiteDatum_pair_classes_has_level A dtU a hP hA Xi muT law i hi c c'
  have hth := GlobalTheory.T.consecutiveClassesKernel_eq_kernelFunction_transported A dtU a hP hA Xi muT law i hi c c'
  have hmv := GlobalTheory.TwU.KerMove.kerTh_move D t.cc t.δ t.B t.χ t.cc_ok t.δ_ok hδ t.χ_ok hLat hVec hEq (ssRec t u μ) (t.rd u μ).lev hl hSS
    _ _ _ _ _ (GlobalTheory.T.transportedLattices_two_classes_admissible t u μ i (i + 1) c c') hc _ _ hu hu'
  rw [hth, ← hmv, hN, hN']
  exact kerTh_prop _ _ _ _ _ _ _ _ _ _ hd z
end GlobalTheory.TwV.SPull
