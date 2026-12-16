-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeightNu.heightNu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:54:14.080334+00:00
-- url     : https://prove2.me/submissions/9323e499-115c-4e05-b957-6e564f6285b6

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_71.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatAtIsCO
import Definitions.hex_54.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylUnipotentIwasawaHeightStatement
import Definitions.hex_ab.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeImageLowerBlocksStatement
import Definitions.hex_d9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarImageGLScalingStatement
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarGLImageScalingStatement
import Definitions.hex_b8.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximalCompactUnitaryArchimedeanStatement
import Definitions.hex_5f.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanHeightDeterminantFormulaStatement
import Definitions.hex_91.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsValueAdelicProductFormulaStatement
import Definitions.hex_13.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarLatticeUnipotentIntegral
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_2d.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absA
import Theorems.hex_db.hex_1b.Thm_Formalism_FourierDecayAlt_P_Mx7_absA
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_CompanionTheory_MM_latAt_isCO
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_83.hex_ef.Thm_GlobalTheory_T_absValue_adelic_product_formula
import Theorems.hex_22.hex_20.Thm_GlobalTheory_T_archimedean_height_determinant_formula
import Theorems.hex_7f.hex_c6.Thm_GlobalTheory_T_haar_image_GL_scaling
import Theorems.hex_b0.hex_eb.Thm_GlobalTheory_T_lattice_image_lower_blocks
import Theorems.hex_1d.hex_19.Thm_GlobalTheory_T_local_haar_GL_image_scaling
import Theorems.hex_e8.hex_43.Thm_GlobalTheory_T_maximal_compact_unitary_archimedean
import Theorems.hex_3d.hex_5b.Thm_GlobalTheory_T_weyl_unipotent_iwasawa_height
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeightNu
open IsDedekindDomain NumberField
set_option maxHeartbeats 2000000
namespace GlobalTheory.CompanionTheory.HeightNu
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (θ : InfFam D), IsInfFam θ → ∀ (H : G D n → ℝ≥0), IsHeight H → ∀ (nb : hermA D n → G D n), IsNMap nb → ∀ w : G D n, mat w = blk4 0 1 (-1) 0 → ∀ (a : GL (Fin n) (AE D)) (lamG : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F), Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv D.host.F v ⊗[D.host.F] D.host.E)), (∀ v, (lamG v).IsAddHaarMeasure) → ∀ b : hermA D n, PositivityTheory.SiegelWeilFormula.Gen.nuA θ (gAt θ a) lamG (latAt a.1) (latAt (adj (a⁻¹).1)) b.1 = ((H (w * nb (pull a b)) : ℝ≥0) : ℝ)⁻¹ := by
  intro D n θ hθ H hH nb hnb w hw a lamG hlam b
  obtain ⟨d, k, k₁, k₂, k₃, k₄, hk, hmk, h3, h4, hH'⟩ := GlobalTheory.T.weyl_unipotent_iwasawa_height D n H hH nb hnb w hw (pull a b)
  have hU := fun τ => GlobalTheory.T.maximal_compact_unitary_archimedean D n θ hθ k hk τ
  rw [hmk] at hU
  have hfin : ∀ v, PositivityTheory.SiegelWeilFormula.Gen.nu2 (lamG v) (latAt a.1 v) (latAt (adj (a⁻¹).1) v) (PositivityTheory.SiegelWeilFormula.Gen.matV v b.1) =
      (absEv D.host.F D.host.E v (unitFin D.host.F D.host.E v (Matrix.GeneralLinearGroup.det d)) : ℝ) := fun v =>
    GlobalTheory.T.local_haar_GL_image_scaling D n a d b k₃ k₄ v (lamG v) (hlam v) (GlobalTheory.T.haar_image_GL_scaling D n v (lamG v) (hlam v)) (GlobalTheory.CompanionTheory.MM.latAt_isCO D n a v)
      h3 h4 (GlobalTheory.T.lattice_image_lower_blocks D n k k₁ k₂ k₃ k₄ hk hmk v)
  have hinf : PositivityTheory.SiegelWeilFormula.Gen.nuInf θ (gAt θ a) (PositivityTheory.SiegelWeilFormula.Gen.matInf b.1) =
      ((∏ τ, ‖θ τ (infPart D (Matrix.GeneralLinearGroup.det d).1)‖₊ ^ 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [NNReal.coe_pow, coe_nnnorm]
    exact GlobalTheory.T.archimedean_height_determinant_formula D n θ hθ a d b k₁ k₂ k₃ k₄ τ (hU τ) h3 h4
  have hfp : ((∏ᶠ v, absEv D.host.F D.host.E v (unitFin D.host.F D.host.E v (Matrix.GeneralLinearGroup.det d)) : ℝ≥0) : ℝ) =
      ∏ᶠ v, ((absEv D.host.F D.host.E v (unitFin D.host.F D.host.E v (Matrix.GeneralLinearGroup.det d)) : ℝ≥0) : ℝ) :=
    MonoidHom.map_finprod NNReal.toRealHom.toMonoidHom (finite_mulSupport_absEv _)
  have e : ((H (w * nb (pull a b)) : ℝ≥0) : ℝ)⁻¹ = ((absA D (Matrix.GeneralLinearGroup.det d) : ℝ≥0) : ℝ) := by
    rw [← NNReal.coe_inv, hH']
  rw [e, GlobalTheory.T.absValue_adelic_product_formula D θ hθ, NNReal.coe_mul, hfp, ← hinf]
  exact congrArg _ (finprod_congr hfin)
end GlobalTheory.CompanionTheory.HeightNu
