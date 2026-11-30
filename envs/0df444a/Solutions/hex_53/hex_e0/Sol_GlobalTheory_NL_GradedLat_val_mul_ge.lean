-- Prove2me | solution 1 for GlobalTheory.NL.GradedLat.val_mul_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:45.449199+00:00
-- url     : https://prove2.me/submissions/50e31d61-e980-48b3-87bd-4b4e2c0ff2d7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
variable {L : Type} [Field L] (v : AddValuation L (WithTop ℚ))
namespace GlobalTheory.NL.GradedLat
theorem _root_.solution {a b : L} {r t : WithTop ℚ} (ha : r ≤ v a) (hb : t ≤ v b) : r + t ≤ v (a * b) := by
  rw [v.map_mul]; exact add_le_add ha hb
end GlobalTheory.NL.GradedLat
