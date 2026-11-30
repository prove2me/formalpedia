-- Prove2me | solution 1 for GlobalTheory.DetIdeal.detSpan_bdual_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:50.041846+00:00
-- url     : https://prove2.me/submissions/ca50327f-fb7c-47b4-91d4-988c2ea6b34b

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Theorems.hex_64.hex_43.Thm_GlobalTheory_DetIdeal_det_mem_one
import Theorems.hex_5c.hex_70.Thm_GlobalTheory_BetaEx_mem_detSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetIdeal
open NumberField Formalism.L2.Pj GlobalTheory.BetaEx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
omit [NumberField E]
namespace GlobalTheory.DetIdeal
theorem _root_.solution (S : Submodule (𝓞 E) (Fin n → E)) : detSpan (bdual S) * detSpan S ≤ 1 := by
  rw [detSpan, detSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := (mem_detSet _ _).1 hx
  obtain ⟨v, hv, rfl⟩ := (mem_detSet _ _).1 hy
  change w.det * v.det ∈ (1 : Submodule (𝓞 E) E)
  rw [← Matrix.det_transpose v, ← Matrix.det_mul]
  exact det_mem_one _ fun i j => hw i _ (hv j)
end GlobalTheory.DetIdeal
