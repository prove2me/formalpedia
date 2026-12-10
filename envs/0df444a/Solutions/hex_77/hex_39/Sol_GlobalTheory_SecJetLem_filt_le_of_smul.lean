-- Prove2me | solution 1 for GlobalTheory.SecJetLem.filt_le_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:19:19.123806+00:00
-- url     : https://prove2.me/submissions/61664e65-f0b9-4ddc-9d9c-1d1baa616d19

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_a5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangentStatement
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmulStatement
import Definitions.hex_a4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreLieBasisLiftStatement
import Definitions.hex_9f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedModelSectionNonvanishingStatement
import Definitions.hex_36.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombinationStatement
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreRigidModelJetsStatement
import Definitions.hex_6c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluationStatement
import Definitions.hex_0e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionIndexCoveringStatement
import Definitions.hex_e9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexEmbeddingSectionPullback
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreHermitianRigidDataStatement
import Definitions.hex_84.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetupStatement
import Definitions.hex_91.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondJetsMoretBailly
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecJetLem
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
namespace GlobalTheory.SecJetLem
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V] (J J' : ℕ → V →ₗ[K] K) (a : K)
    (hJ : ∀ k, J' k = a ^ k • J k) : ∀ i, filt J i ≤ filt J' i
  | 0 => le_rfl
  | i + 1 => by
    refine inf_le_inf (solution J J' a hJ i) fun v hv => ?_
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hJ, LinearMap.smul_apply, hv, smul_zero]
end GlobalTheory.SecJetLem
