-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Adelic.SatLine.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:06.329071+00:00
-- url     : https://prove2.me/submissions/2dd6b769-689b-4260-9754-386574625f58

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b7.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIdealIndexPlaces
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
import Theorems.hex_a6.hex_f3.Thm_UpperTheory_Reformulated_B_P6_r03a_GlobalTheory_CompanionTheory_Adelic_SatLine_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic GlobalTheory.CompanionTheory.Adelic.SatLine
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Adelic.SatLine
theorem _root_.solution (M : Submodule (𝓞 K) (Fin n → K)) {x : Fin n → K}
    (hx : x ∈ Submodule.span K (M : Set (Fin n → K))) :
    ∃ c : 𝓞 K, c ≠ 0 ∧ c • x ∈ M :=
  _root_.UpperTheory.Reformulated.B.P6.r03a.GlobalTheory.CompanionTheory.Adelic.SatLine.exists_smul_mem M hx
end GlobalTheory.CompanionTheory.Adelic.SatLine
