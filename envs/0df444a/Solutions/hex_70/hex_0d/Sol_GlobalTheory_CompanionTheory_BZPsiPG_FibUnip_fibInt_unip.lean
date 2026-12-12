-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.FibUnip.fibInt_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:04:36.310344+00:00
-- url     : https://prove2.me/submissions/7d8c4d8e-8aed-41bd-965a-2177ce9c71d3

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_87.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralIntertwinesLevi
import Theorems.hex_9d.hex_5e.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibUnip_fibInt_col
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2c.hex_60.Thm_GlobalTheory_CompanionTheory_BZPsiPG_exists_top_mid
import Theorems.hex_79.hex_ff.Thm_GlobalTheory_CompanionTheory_BZPsiPG_exists_uM_of_mem
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibUnip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibUnip
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (Mir k i) V) (σ : Representation ℂ (GL (Fin t) k) W), IsSmooth τ → IsSmooth σ → ∀ [MeasurableSpace (Fin t → k)] [BorelSpace (Fin t → k)] (μ : MeasureTheory.Measure (Fin t → k)) [μ.IsAddHaarMeasure], ∀ (f : cIndSpace (HPG k i t) (hRep τ σ)) (u : Mir k (i + t)), u ∈ MirUin k (i + t) → ∀ g : GL (Fin (i + t)) k, fibInt μ (prodPG τ σ u f) g = fibInt μ f g := by
  intro k _ _ _ _ i t V W _ _ _ _ τ σ hτ hσ _ _ μ _ f u hu g
  refine Exists.elim (exists_uM_of_mem k (i + t) hu) fun y hy => ?_
  refine Exists.elim (exists_top_mid k i t ((g : Matrix (Fin (i + t)) (Fin (i + t)) k).mulVec y)) fun x hx => ?_
  refine Exists.elim hx fun m hxm => ?_
  exact (congrArg (fun u' => fibInt μ (prodPG τ σ u' f) g) hy).trans
    (fibInt_col τ σ hτ hσ μ f y g x m hxm)
end GlobalTheory.CompanionTheory.BZPsiPG.FibUnip
