-- Prove2me | solution 1 for GlobalTheory.LevelHecke.ratSpan_blockAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:49.971182+00:00
-- url     : https://prove2.me/submissions/a822e2e8-6455-4e56-a6e1-4dedd90b2533

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorPreservesRationality
import Theorems.hex_28.hex_73.Thm_GlobalTheory_LevelHecke_exists_of_mem_ratSpan
import Theorems.hex_8b.hex_e5.Thm_GlobalTheory_LevelHecke_map_mem_ratSpan
import Theorems.hex_30.hex_af.Thm_Formalism_GradedWeylDivisibility_blockActTensor
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_3c.hex_66.Thm_Formalism_L2_Col_map_blockAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix
open scoped TensorProduct Pointwise
variable {D : D7} {n : ℕ}
namespace GlobalTheory.LevelHecke
theorem _root_.solution (lam : D.what₂.Tau → DomWeight n) (g : D.what₂.Tau → Matrix (Fin n) (Fin n) D.what₂.LL)
    {P : MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ} (hP : P ∈ RatSpan D lam) :
    Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (g τ).map D.what₂.embLL) P ∈ RatSpan D lam := by
  obtain ⟨F, hF, rfl⟩ := exists_of_mem_ratSpan lam hP
  rw [← Formalism.L2.Col.map_blockAct]
  apply map_mem_ratSpan
  exact (Formalism.GradedWeylDivisibility.blockActTensor D.what₂.LL D.what₂.LL D.what₂.Tau n n g).2 (fun τ => nablaSq D.what₂.LL n (lam τ))
    (fun τ => nablaSq D.what₂.LL n (lam τ)) (fun τ f hf => Formalism.GradedWeylDivisibility.dualWeylRowStable D.what₂.LL n n _ _ f hf) F hF
end GlobalTheory.LevelHecke
