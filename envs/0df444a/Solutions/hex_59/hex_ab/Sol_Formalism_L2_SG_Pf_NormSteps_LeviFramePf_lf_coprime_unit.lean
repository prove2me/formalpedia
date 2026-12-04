-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_coprime_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:38:08.47987+00:00
-- url     : https://prove2.me/submissions/1fa6a6a2-6fa9-4950-9efb-c86ffb8cc896

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable {I : AutInst} {g : ℕ} {ε : I.E ⊗[I.F] Af I.F}
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution
    (hU : ∀ s ∈ IntAf I.F I.E, ∃ s' ∈ IntAf I.F I.E, ε * ((1 + (g : I.E ⊗[I.F] Af I.F) * s) * s') = ε)
    {c : ℕ} (hc : Nat.Coprime c g) : ∃ t ∈ IntAf I.F I.E, ε * ((c : I.E ⊗[I.F] Af I.F) * t) = ε := by
  have h1 : (c : ℤ) * Nat.gcdA c g + (g : ℤ) * Nat.gcdB c g = 1 := by
    have := Nat.gcd_eq_gcd_ab c g
    rw [Nat.Coprime.gcd_eq_one hc, Nat.cast_one] at this
    exact this.symm
  obtain ⟨s', hs', he⟩ := hU ((-(Nat.gcdB c g) : ℤ) : I.E ⊗[I.F] Af I.F) (intCast_mem _ _)
  refine ⟨((Nat.gcdA c g : ℤ) : I.E ⊗[I.F] Af I.F) * s', mul_mem (intCast_mem _ _) hs', ?_⟩
  have h2 : (c : I.E ⊗[I.F] Af I.F) * ((Nat.gcdA c g : ℤ) : I.E ⊗[I.F] Af I.F) =
      1 + (g : I.E ⊗[I.F] Af I.F) * ((-(Nat.gcdB c g) : ℤ) : I.E ⊗[I.F] Af I.F) := by
    have h3 := congrArg (fun z : ℤ => (z : I.E ⊗[I.F] Af I.F)) h1
    push_cast at h3 ⊢
    linear_combination h3
  rw [show (c : I.E ⊗[I.F] Af I.F) * (((Nat.gcdA c g : ℤ) : I.E ⊗[I.F] Af I.F) * s') =
    ((c : I.E ⊗[I.F] Af I.F) * ((Nat.gcdA c g : ℤ) : I.E ⊗[I.F] Af I.F)) * s' from (mul_assoc _ _ _).symm, h2]
  exact he
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
