-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftCusp.exists_nat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:36:15.815745+00:00
-- url     : https://prove2.me/submissions/2cc61db4-7395-4c30-87b7-73ee24350cf9

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_19.hex_46.Thm_GroundTheory_Global_exists_mul_mem_integralFiniteAdeles_of_isCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftCusp
open GroundTheory.Automorphic GroundTheory.Automorphic.GL2Classical GroundTheory.Automorphic.AutomorphicForm
open AdelicGLn GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GlobalTheory.CompanionTheory.LiftCusp
theorem _root_.solution (e : 𝔸f) :
    ∃ D : ℕ, 0 < D ∧ (D : 𝔸f) * e ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := by
  obtain ⟨d, hd0, hd⟩ := exists_mul_mem_integralFiniteAdeles_of_isCompact (K := ℚ)
    (isCompact_singleton (x := e))
  set z : ℤ := Rat.ringOfIntegersEquiv d
  have hz0 : z ≠ 0 := by
    intro h
    exact hd0 (Rat.ringOfIntegersEquiv.injective (by rw [map_zero]; exact h))
  have hdz : algebraMap (𝓞 ℚ) ℚ d = z := (Rat.ringOfIntegersEquiv_apply_coe d).symm
  refine ⟨z.natAbs, Int.natAbs_pos.2 hz0, ?_⟩
  have h1 := hd e rfl
  rw [hdz, map_intCast] at h1
  rcases Int.natAbs_eq z with h | h
  · have hD1 : ((z.natAbs : ℕ) : ℤ) = z := by omega
    rw [show (z.natAbs : 𝔸f) = (z : 𝔸f) by rw [← Int.cast_natCast, hD1]]
    exact h1
  · have hD2 : ((z.natAbs : ℕ) : ℤ) = -z := by omega
    rw [show (z.natAbs : 𝔸f) = -(z : 𝔸f) by rw [← Int.cast_natCast, hD2, Int.cast_neg], neg_mul]
    exact neg_mem h1
end GlobalTheory.CompanionTheory.LiftCusp
