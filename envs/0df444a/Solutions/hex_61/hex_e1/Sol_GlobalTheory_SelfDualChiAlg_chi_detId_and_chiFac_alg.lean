-- Prove2me | solution 1 for GlobalTheory.SelfDualChiAlg.chi_detId_and_chiFac_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:26.04249+00:00
-- url     : https://prove2.me/submissions/79e4e96e-c5bc-44fd-8b0c-d51d8ad6851c

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLaws
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_60.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiDetIdAndChiFacAlg
import Theorems.hex_ec.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_relative_determinant_norm_one
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId
import Theorems.hex_eb.hex_a1.Thm_Formalism_L2_Ker_Base_chiFac_ne_zero
import Theorems.hex_cb.hex_25.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_stdL_isSD
import Theorems.hex_ae.hex_ed.Thm_GlobalTheory_FourthRootStd_stdL_isSD
import Theorems.hex_52.hex_7d.Thm_GlobalTheory_Mem_NatEqui_chiFac_ne_zero
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_MomT_FromComb_chiFac_mem
import Theorems.hex_a2.hex_9d.Thm_GlobalTheory_MomT_FromComb_chi_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SelfDualChiAlg
namespace GlobalTheory.SelfDualChiAlg
theorem _root_.solution : ∀ (D : D7) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ →
    (∀ (N : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)), Even N → IsSDLat D.host.E N L →
      χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D N) L) ∈ TaylorLogMetric.Qbar) ∧
    ∀ {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
      TaylorLogMetric.admitted D N N' L L' → Base.chiFac χ N N' L L' ∈ TaylorLogMetric.Qbar ∧ Base.chiFac χ N N' L L' ≠ 0 := by
  intro D χ hχ
  refine ⟨fun N L hN hL => ?_, fun L L' hA => ⟨GlobalTheory.MomT.FromComb.chiFac_mem hχ hA, ?_⟩⟩
  · exact GlobalTheory.MomT.FromComb.chi_mem hχ
      (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.relative_determinant_norm_one D N _ L hN (GlobalTheory.FourthRootStd.stdL_isSD D N) hL)
  · exact GlobalTheory.Mem.NatEqui.chiFac_ne_zero hχ hA.2.2.1 hA.2.2.2
end GlobalTheory.SelfDualChiAlg
