-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajHeightK.norm_coe_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:02.87081+00:00
-- url     : https://prove2.me/submissions/76068eea-4114-4a69-8a1b-94f1848cecba

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_df.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound
import Theorems.hex_6c.hex_9b.Thm_GroundTheory_Automorphic_Reduction_finComp_ratVec
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Automorphic_Reduction_norm_le_one_of_mem
import Theorems.hex_eb.hex_89.Thm_GroundTheory_Global_coe_mem_adicCompletionIntegers_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeightK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.MajHeightK
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    ‖Reduction.finComp v (Reduction.ratVec (fun _ : Fin 1 => (a : K))) 0‖ ≤ 1 := by
  refine Reduction.norm_le_one_of_mem v ?_
  rw [Reduction.finComp_ratVec]
  refine (coe_mem_adicCompletionIntegers_iff v (a : K)).2 ?_
  exact HeightOneSpectrum.valuation_le_one v a
end GlobalTheory.CompanionTheory.MajHeightK
