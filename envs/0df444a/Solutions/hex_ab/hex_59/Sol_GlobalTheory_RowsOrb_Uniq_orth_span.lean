-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Uniq.orth_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:11:47.142307+00:00
-- url     : https://prove2.me/submissions/71d04d7f-9210-4cbd-9fa4-4bf6ca61d3c0

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_ab.hex_b4.Thm_GlobalTheory_RowsOrb_Uniq_pair_sum_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {D : D7}
namespace GlobalTheory.RowsOrb.Uniq
theorem _root_.solution {x : (VS D).V} {r : ℕ} {v : Fin r → (VS D).V} (H : ∀ b, (VS D).hT x (v b) = 0)
    {y : (VS D).V} (hy : y ∈ Submodule.span D.host.E (Set.range v)) : (VS D).hT x y = 0 := by
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D.host.E).1 hy
  exact pair_sum_zero H s
end GlobalTheory.RowsOrb.Uniq
