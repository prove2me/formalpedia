-- Prove2me | solution 1 for GlobalTheory.T.de_rham_cohomology_projective_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:45:25.768166+00:00
-- url     : https://prove2.me/submissions/45df6e0a-c808-4500-800b-9e8d84df4204

import Mathlib
import Definitions.hex_9a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModule
import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_97.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModuleStatement
import Theorems.hex_4d.hex_27.Thm_GlobalTheory_HdRDescent_projective_of_algebraicClosure
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (k : Type) [Field k], (∀ (B₀ : Over (Sp (AlgebraicClosure k))) [GrpObj B₀] [IsCommMonObj B₀], IsAbelianScheme B₀ → ∀ b : OAct (𝓞 F) B₀, letI := tensorModule (dp0 (AlgebraicClosure k)) (𝟙 _) b; Module.Projective (AlgebraicClosure k ⊗[ℤ] 𝓞 F) (HdR B₀)) → ∀ (A₀ : Over (Sp k)) [GrpObj A₀] [IsCommMonObj A₀], IsAbelianScheme A₀ → ∀ a : OAct (𝓞 F) A₀, letI := tensorModule (dp0 k) (𝟙 _) a; Module.Projective (k ⊗[ℤ] 𝓞 F) (HdR A₀) := by
  first | exact @GlobalTheory.HdRDescent.projective_of_algebraicClosure | exact GlobalTheory.HdRDescent.projective_of_algebraicClosure | (intros; apply GlobalTheory.HdRDescent.projective_of_algebraicClosure <;> assumption)
end _root_.GlobalTheory.T
