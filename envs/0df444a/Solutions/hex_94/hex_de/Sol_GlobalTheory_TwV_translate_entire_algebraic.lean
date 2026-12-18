-- Prove2me | solution 1 for GlobalTheory.TwV.translate_entire_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:59.886451+00:00
-- url     : https://prove2.me/submissions/541020f0-9a90-4ae6-8ea9-258453ad55d2

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyNonzeroThetaVectorsNumberField
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_28.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TranslateEntireAlgebraic
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_c5.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_diff
import Theorems.hex_16.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_vector_bound_link
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_72.hex_d3.Thm_GlobalTheory_ThLoc_Alg_algTAll
import Theorems.hex_aa.hex_bd.Thm_GlobalTheory_ThLoc_algTAll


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
namespace GlobalTheory.TwV
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → TaylorLogMetric.IsChi D χ → ∀ (a b : ℕ) (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)), TaylorLogMetric.admitted D a b N N' → ∀ s : TaylorLogMetric.VC D a b, (∃ m : ℕ, 0 < m ∧ m • s ∈ TaylorLogMetric.La D B.tor N N') → Differentiable ℂ (TaylorLogMetric.U D B.tor s (B.eNat χ a b N N')) ∧ TaylorLogMetric.CoefIn D (TaylorLogMetric.U D B.tor s (B.eNat χ a b N N')) TaylorLogMetric.Qbar := by
  intro D cc δ B χ hc hδ hχ a b N N' hA s hs
  obtain ⟨h1, -⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.vector_bound_link D cc hc δ hδ B χ hχ a b N N' hA
  exact ⟨Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.U_diff _ s h1.1, fun α => GlobalTheory.ThLoc.algTAll D cc δ B χ hc hδ hχ a b N N' hA s hs α⟩
end GlobalTheory.TwV
