-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.gmap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:28.952662+00:00
-- url     : https://prove2.me/submissions/1c7584da-0796-4945-b5d8-4beebbd5bc64

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral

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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution {D : Formalism.BasicNotions.D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (h : Formalism.HermitianLatticesTheory.gmap n Λ = Λ) {y : (VS D).V} (hy : y ∈ Λ) :
    n y ∈ Λ := by
  rw [← h]
  exact ⟨y, hy, rfl⟩
end PI.UnitaryGroupMassFormula.CntFormula
