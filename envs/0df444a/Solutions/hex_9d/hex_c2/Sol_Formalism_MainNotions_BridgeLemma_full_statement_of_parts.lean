-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.full_statement_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:06:00.665497+00:00
-- url     : https://prove2.me/submissions/191cc9b4-ca4f-458e-88c6-f49a9e8da6e2

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Cres : ℝ) (n₀ : ℕ) (A Cb C c cb : ℝ) (i0 : HarishChandraFormulaStatement D) (i1 : IntegralityFromMetric D)
    (i2 : IntegrabilityFromDecay D) (i3 : AbstractGroupProjectorForDatum D) (i4 : LocalProjectorFromSchur D) (i5 : HodgeTateFromSandwich D n₀ A Cb)
    (i6 : TowerRallisLemma D Cres n₀ A Cb C c cb) : Stmt D Cres n₀ A Cb C c cb := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  have p0 := i0 ⟨a2, a3⟩
  have p1 := i1 p0
  have p2 := i2 p1
  have p4 := i4 a1 p2 i3
  have p5 := i5 ⟨a1, a6, a8⟩ p1 p4
  exact ⟨p0, p1, p2, i3, p4, p5, i6 ⟨a4, a5, a6, a7, a8⟩ p1 p5⟩
end Formalism.MainNotions.BridgeLemma
