-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingProperties.unitaryEmbedding_continuous_hom_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:31:24.750302+00:00
-- url     : https://prove2.me/submissions/8f4ade5f-5328-44d8-8006-8fa02b3c329f

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Theorems.hex_85.hex_5f.Thm_GlobalTheory_UnitaryEmbeddingProperties_unitaryEmbedding_mul
import Theorems.hex_37.hex_9f.Thm_GlobalTheory_UnitaryEmbeddingProperties_unitaryEmbedding_rational
import Theorems.hex_d7.hex_c4.Thm_GlobalTheory_UnitaryEmbeddingProperties_continuous_unitaryEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitaryEmbeddingProperties
variable {D : D7} {A B : HSp D} {c : ℕ} {ε : D.host.E}
namespace GlobalTheory.UnitaryEmbeddingProperties
theorem _root_.solution : ∀ {D : D7} {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε), Continuous (stabilizerEmbedding d) ∧
    (∀ g h, stabilizerEmbedding d (g * h) = stabilizerEmbedding d g * stabilizerEmbedding d h) ∧ ∀ γ ∈ GQ A, stabilizerEmbedding d γ ∈ GQ B :=
  fun d => ⟨continuous_unitaryEmbedding d, unitaryEmbedding_mul d, unitaryEmbedding_rational d⟩
end GlobalTheory.UnitaryEmbeddingProperties
