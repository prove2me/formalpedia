-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeChoice.conductor_le_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:23.30798+00:00
-- url     : https://prove2.me/submissions/e584fda1-3a0e-45c8-a6d7-ef8f7dd669b5

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtension
import Theorems.hex_ac.hex_32.Thm_GroundTheory_LocalField_continuous_traceChar
import Theorems.hex_29.hex_3e.Thm_GroundTheory_LocalField_traceChar_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeChoice
open scoped Pointwise
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.LatticeChoice
theorem _root_.solution {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1)
    {x : E} (hx : x ≠ 0) {n : ℤ}
    (h : ∀ r ∈ valBall E n, χ (Algebra.trace F E (x * r)) = 1) :
    addCharConductor (traceChar E χ) ≤ n + ord x := by
  refine (isTrivialOn_iff (continuous_traceChar hχ hχ1) (traceChar_ne_one hχ hχ1) _).1 ?_
  intro y hy
  have hy' : y ∈ x • (valBall E n : Set E) := by
    rw [smul_valBall hx]; exact hy
  obtain ⟨r, hr, rfl⟩ := hy'
  exact h r hr
end GlobalTheory.CompanionTheory.LatticeChoice
