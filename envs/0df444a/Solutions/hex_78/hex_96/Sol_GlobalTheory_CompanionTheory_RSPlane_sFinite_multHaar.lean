-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.sFinite_multHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:18:02.634478+00:00
-- url     : https://prove2.me/submissions/6f9c6eab-9780-457e-ad60-1d894ee086a2

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution : SFinite (multHaar F) := by
  have h1 : SecondCountableTopology Fˣ :=
    (isOpenEmbedding_units_val (K := F)).isEmbedding.secondCountableTopology
  have h2 : LocallyCompactSpace Fˣ := (isOpenEmbedding_units_val (K := F)).locallyCompactSpace
  infer_instance
end GlobalTheory.CompanionTheory.RSPlane
