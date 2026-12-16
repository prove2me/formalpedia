-- Prove2me | solution 1 for GlobalTheory.T.linear_form_real_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:01:40.205699+00:00
-- url     : https://prove2.me/submissions/33da53e1-97b1-4db5-930e-cea6058e9301

import Mathlib
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombination
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombinationStatement
import Theorems.hex_75.hex_32.Thm_GlobalTheory_PolFanReal_linearForm_of_toReal_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (m : ℕ)
    (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ) (be : LinearMap.BilinForm ℤ X),
    GlobalTheory.PolFan.toReal be = ∑ i, c i • GlobalTheory.PolFan.toReal (γ i) → ((ℓ be : ℤ) : ℝ) = ∑ i, c i * (ℓ (γ i) : ℝ) := by
  first | exact @GlobalTheory.PolFanReal.linearForm_of_toReal_eq | exact GlobalTheory.PolFanReal.linearForm_of_toReal_eq | (intros; apply GlobalTheory.PolFanReal.linearForm_of_toReal_eq <;> assumption)
end _root_.GlobalTheory.T
