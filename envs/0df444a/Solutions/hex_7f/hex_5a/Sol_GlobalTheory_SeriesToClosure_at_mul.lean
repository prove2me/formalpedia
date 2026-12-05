-- Prove2me | solution 1 for GlobalTheory.SeriesToClosure.at_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:07.73385+00:00
-- url     : https://prove2.me/submissions/be06d8c2-3a88-49bf-bdba-ed3b8c97454c

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_96.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAndHasSumKAvg
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_d1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverageStatement
import Definitions.hex_ba.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentityStatement
import Definitions.hex_8c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RankOneOperatorMemOfTranslationAverageClosedStatement
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Theorems.hex_ee.hex_c0.Thm_GlobalTheory_AdelicU_conj_mul
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_LowTypeDetermined_conj_inv_mem
import Theorems.hex_c8.hex_d3.Thm_GlobalTheory_PointAtPlaceHom_atTau_mul
import Theorems.hex_71.hex_3c.Thm_GlobalTheory_TypeSum_GrowthAtPlace_conj_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesToClosure
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.REAL MeasureTheory Matrix
open GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin V.rank → Bool)
  (σ : Mx V.rank → (H →L[ℂ] H)) (P : Mx V.rank)
variable {θ V τ ε σ P}
namespace GlobalTheory.SeriesToClosure
theorem _root_.solution (hθ : IsInfFam (D := D) θ) (hP : IsUnit P) (hJ : Pᴴ * Jm ε * P = gramAt D V τ) {a b : Mx V.rank}
    (ha : a ∈ UJset ε) (hb : b ∈ UJset ε) :
    atTau θ V τ (P⁻¹ * (a * b) * P) = atTau θ V τ (P⁻¹ * a * P) * atTau θ V τ (P⁻¹ * b * P) := by
  rw [GrowthAtPlace.conj_mul hP, atTau_mul hθ V τ (conj_inv_mem hP hJ ha) (conj_inv_mem hP hJ hb)]
end GlobalTheory.SeriesToClosure
