-- Prove2me | solution 1 for GlobalTheory.FNExpD.hasQ_DD_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:27:01.886124+00:00
-- url     : https://prove2.me/submissions/f28814ac-34df-44b0-9bc7-c0d78bfc7fdf

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_86.hex_4e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModEvalMF
import Definitions.hex_7c.hex_aa.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDeltaInt
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesOfHasQStatement
import Definitions.hex_63.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspExpansionDiscriminantIntegerLeadingOne
import Theorems.hex_e9.hex_c7.Thm_GlobalTheory_QFam_hasQ_iff
import Theorems.hex_cb.hex_a7.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_hasSum
import Theorems.hex_32.hex_6d.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_hasSum
import Theorems.hex_ba.hex_48.Thm_ReciprocityTheory_ChartRestriction_L1_dC_eq
import Theorems.hex_a7.hex_e1.Thm_ReciprocityTheory_ChartRestriction_L1_isMF_DD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FNExpD
namespace GlobalTheory.FNExpD
theorem _root_.solution : HasQ 1 DD fun n => ((PowerSeries.coeff n ReciprocityTheory.ChartRestriction.L1.dZ : ℤ) : ℂ) := by
  rw [hasQ_iff]
  intro τ
  have := ReciprocityTheory.ChartRestriction.L1.isMF_DD.hasSum τ
  rw [← ReciprocityTheory.ChartRestriction.L1.dC_eq] at this
  simpa [ReciprocityTheory.ChartRestriction.L1.qm, ReciprocityTheory.ChartRestriction.L1.dC, PowerSeries.coeff_map] using this
end GlobalTheory.FNExpD
