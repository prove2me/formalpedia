-- Prove2me | solution 1 for GlobalTheory.CentreSmooth.transFam_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:10:38.968939+00:00
-- url     : https://prove2.me/submissions/b25feeb6-6e23-4554-85d1-d69e1ca4b4f6

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CentreSmooth
theorem _root_.solution (φ : Sm E a) (g : GA E a) (w : GL (Fin a) (Cinf E)) :
    transFam φ g (toL w.val) = chartL g (rt E a (infGL E a w) φ) := Subtype.ext <| by
  change (fun x => chart φ.1 g (rmul (toL w.val) x)) = chart (fun x => φ.1 (x * infGL E a w)) g
  rw [chart_rt_inf]
  rfl
end GlobalTheory.CentreSmooth
