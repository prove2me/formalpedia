-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.adelic_admissible_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:24:02.052191+00:00
-- url     : https://prove2.me/submissions/e2545866-dabe-4c3e-a47c-6c1094d48f0f

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] (κ : Type) [Fintype κ]
    (a : ℂ) : ∀ l ∈ (adeleClass F).adm κ, a • l ∈ (adeleClass F).adm κ :=
  fun _ h g hg => (h g hg).elim fun T hT => ⟨a • T, fun f => congrArg (a • ·) (hT f)⟩
end GlobalTheory.WeilM.SiegelModel
