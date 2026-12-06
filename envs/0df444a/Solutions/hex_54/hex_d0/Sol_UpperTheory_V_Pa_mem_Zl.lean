-- Prove2me | solution 1 for UpperTheory.V.Pa.mem_Zl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:30:57.697721+00:00
-- url     : https://prove2.me/submissions/f970e651-8b08-4fc1-84ca-8899793a4aea

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_a1.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_IsDualPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {R Γ M : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)
variable [TopologicalSpace Γ]
namespace UpperTheory.V.Pa
theorem _root_.solution {z : Γ → M} : z ∈ Zl ρ ↔ IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + ρ g (z h) := Iff.rfl
end UpperTheory.V.Pa
