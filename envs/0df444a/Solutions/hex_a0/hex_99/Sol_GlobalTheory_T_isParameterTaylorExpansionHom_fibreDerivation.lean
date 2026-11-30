-- Prove2me | solution 1 for GlobalTheory.T.isParameterTaylorExpansionHom_fibreDerivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:27:47.695861+00:00
-- url     : https://prove2.me/submissions/5674d211-8b19-48e4-9e29-58bef9d85f5e

import Mathlib
import Definitions.hex_b1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParameterTaylorExpansionHomFibreDerivation
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_83.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParameterTaylorExpansionHomFibreDerivationStatement
import Theorems.hex_1b.hex_4f.Thm_GlobalTheory_AnPer_isTay_dw_lTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] [DecidableEq I] {g : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] (N : ℕ) (t : I → R) (W : Opens (Tot I g)) (W₀ : Opens (Tot Empty g)), (∀ p ∈ W₀, (((0 : I → ℂ), p.2) : Tot I g) ∈ W) → ∀ ρ : Hol W →+* R ⊗[ℂ] Hol W₀, IsTay N t ρ → ∀ (a : Fin g) (h : Hol W), ρ (dw a h) = LinearMap.lTensor R (dw a).toLinearMap (ρ h) := by
  first | exact @GlobalTheory.AnPer.isTay_dw_lTensor | exact GlobalTheory.AnPer.isTay_dw_lTensor | (intros; apply GlobalTheory.AnPer.isTay_dw_lTensor <;> assumption)
end _root_.GlobalTheory.T
