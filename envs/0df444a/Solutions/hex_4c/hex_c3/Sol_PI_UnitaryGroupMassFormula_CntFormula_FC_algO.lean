-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.FC.algO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:52.891304+00:00
-- url     : https://prove2.me/submissions/16b3734e-4365-46e4-a802-17ca0c9663b6

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
namespace PI.UnitaryGroupMassFormula.CntFormula.FC
theorem _root_.solution (c : 𝒪[F]) : algebraMap F E (c : F) ∈ M.L.O :=
  (M.L.O_def _).2 (by
    rw [show algebraMap F E (c : F) = algebraMap 𝒪[F] E c from
      (IsScalarTower.algebraMap_apply 𝒪[F] F E c).symm]
    exact isIntegral_algebraMap)
end PI.UnitaryGroupMassFormula.CntFormula.FC
