-- Prove2me | solution 1 for Formalism.IndefR.Fin.psi_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:19:31.673485+00:00
-- url     : https://prove2.me/submissions/281e4534-bd4e-4fc2-a33e-245963512e3d

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_89.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EqZeroOfMemFactorial
import Definitions.hex_92.hex_56.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThC
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_f9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IsOpenIntSub
import Definitions.hex_60.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_Imports
import Definitions.hex_a5.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInterAlt
import Definitions.hex_d3.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharStd
import Theorems.hex_4a.hex_54.Thm_Formalism_IndefR_Fin_psi_nondeg_fin
import Theorems.hex_aa.hex_c9.Thm_Formalism_IndefR_Fin_psi_nondeg_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Topology NumberField.InfinitePlace.Completion
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (b : AF D.host.F) (h : ∀ y : AF D.host.F, ψ (b * y) = 1) : b = 0 := by
  obtain ⟨b1, b2⟩ := b
  have h1 : b1 = 0 := psi_nondeg_inf hψ b1 fun s => by
    have := h (pairA D.host.F s 0)
    change ψ (pairA D.host.F (b1 * s) (b2 * 0)) = 1 at this
    rwa [mul_zero] at this
  have h2 : b2 = 0 := psi_nondeg_fin hψ b2 fun y => by
    have := h (pairA D.host.F 0 y)
    change ψ (pairA D.host.F (b1 * 0) (b2 * y)) = 1 at this
    rwa [mul_zero] at this
  subst h1
  subst h2
  rfl
end Formalism.IndefR.Fin
