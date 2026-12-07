-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftCusp.levelIdeal_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:20.236198+00:00
-- url     : https://prove2.me/submissions/3f276a53-259d-474a-9d02-7e033c35b5cc

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm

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
theorem _root_.solution {A B : ℕ} (h : A ∣ B) : levelIdeal B ⊆ levelIdeal A := by
  obtain ⟨c, rfl⟩ := h
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(c : 𝔸f) * t, mul_mem (natCast_mem _ c) ht, by push_cast; ring⟩
end GlobalTheory.CompanionTheory.LiftCusp
