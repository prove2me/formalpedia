-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.unipotentIntegral_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:26:58.234829+00:00
-- url     : https://prove2.me/submissions/c53d3245-aa8a-4ad0-ad42-eb7311ef7719

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ N0 F0 Λ)
    (x y : (VS D).V) : (VS D).hT (n x) (n y) = (VS D).hT x y := by
  obtain ⟨hL, -, -⟩ := hn
  unfold NLam at hL
  obtain ⟨hA, -, -⟩ := hL
  unfold IsAutLam at hA
  exact hA.1 x y
end PI.UnitaryGroupMassFormula.CntFormula
