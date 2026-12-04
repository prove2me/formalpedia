-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.tmul_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:59:55.341981+00:00
-- url     : https://prove2.me/submissions/2397cc8c-c1ec-44f3-ae26-4f9a799689b7

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_8a.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DualBetaReferenceCongruence
import Definitions.hex_10.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxKLevi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace PI.UnitaryDimensionFormula
theorem _root_.solution {e : Af X.B.I.F} (he : e ∈ Formalism.UG.intAd X.B.I.F) :
    ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] e) ∈ IntAf X.B.I.F X.B.I.E :=
  Subring.subset_closure (Or.inr ⟨⟨e, he⟩, rfl⟩)
end PI.UnitaryDimensionFormula
