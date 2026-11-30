-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.div_mem_intW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:46.139163+00:00
-- url     : https://prove2.me/submissions/681e43f0-6be9-442b-890e-8c3698536062

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_2b.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_RemainingPrimesOfAdmitted
import Theorems.hex_4c.hex_15.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_mem_intW_of
import Theorems.hex_25.hex_49.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_vAdd_mul__d8c64f300812


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) {a b : D.what₂.LL} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : vAdd (D.plEq w) a ≤ vAdd (D.plEq w) b) : b / a ∈ intW D.what₂.places w := by
  have hq : b / a ≠ 0 := div_ne_zero hb ha
  refine mem_intW_of D w hq ?_
  have h1 : vAdd (D.plEq w) (a * (b / a)) = vAdd (D.plEq w) a + vAdd (D.plEq w) (b / a) := vAdd_mul' _ ha hq
  rw [mul_div_cancel₀ b ha] at h1
  omega
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
