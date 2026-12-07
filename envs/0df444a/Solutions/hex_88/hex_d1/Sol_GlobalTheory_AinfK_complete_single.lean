-- Prove2me | solution 1 for GlobalTheory.AinfK.complete_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:41:25.955713+00:00
-- url     : https://prove2.me/submissions/cc31d213-11eb-40ec-b317-516c4308ddb0

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_93.hex_8f.Thm_GlobalTheory_AinfK_complete_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
namespace GlobalTheory.AinfK
theorem _root_.solution {y : AK K} (hy : ¬ IsUnit (red K y)) : IsAdicComplete (Ideal.span {y}) (AK K) := by
  have := complete_pair (x := 0) (map_zero _) hy
  rwa [Ideal.span_insert_zero] at this
end GlobalTheory.AinfK
