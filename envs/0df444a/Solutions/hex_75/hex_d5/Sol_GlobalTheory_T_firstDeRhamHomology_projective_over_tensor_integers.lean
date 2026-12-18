-- Prove2me | solution 1 for GlobalTheory.T.firstDeRhamHomology_projective_over_tensor_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:10:24.698219+00:00
-- url     : https://prove2.me/submissions/cf1b28cd-a10a-403e-98e1-8ba845a2eba7

import Mathlib
import Definitions.hex_85.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstDeRhamHomologyProjectiveOverTensorIntegers
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_94.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstDeRhamHomologyProjectiveOverTensorIntegersStatement
import Theorems.hex_96.hex_d6.Thm_GlobalTheory_CrysProj_hdR_projective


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (k : Type) [Field k] (A₀ : Over (Sp k)) [GrpObj A₀] [IsCommMonObj A₀], IsAbelianScheme A₀ → ∀ a : OAct (𝓞 F) A₀, letI := tensorModule (dp0 k) (𝟙 _) a; Module.Projective (k ⊗[ℤ] 𝓞 F) (HdR A₀) := by
  first | exact @GlobalTheory.CrysProj.hdR_projective | exact GlobalTheory.CrysProj.hdR_projective | (intros; apply GlobalTheory.CrysProj.hdR_projective <;> assumption)
end _root_.GlobalTheory.T
