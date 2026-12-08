-- Prove2me | solution 3 for UpperTheory.V.Pa.mem_Zl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:21.456258+00:00
-- url     : https://prove2.me/submissions/b6499768-99dc-46f9-a763-e553382043bc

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
theorem solution {z : Γ → M} : z ∈ Zl ρ ↔ IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + ρ g (z h) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsLocallyConstant; first | tauto | simp_all | grind | aesop)
