-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.ThreeTorsionChord.dbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:02:16.176043+00:00
-- url     : https://prove2.me/submissions/fea38bf0-c505-46da-a731-ba9651f6453a

import Mathlib
import Definitions.hex_89.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedDefs
import Definitions.hex_77.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementK
import Definitions.hex_c5.hex_94.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsNoPrimeToPTorsion
import Definitions.hex_0a.hex_e8.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_TorInt
import Definitions.hex_18.hex_29.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorsUnit3
import Theorems.hex_e8.hex_dd.Thm_Formalism_ELL_FormalGroupPointsTorsion_add_lt
import Theorems.hex_4c.hex_e2.Thm_Formalism_ELL_FormalGroupPointsTorsion_mul_le_of_one
import Theorems.hex_c0.hex_24.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_lt
import Theorems.hex_f3.hex_de.Thm_Formalism_ELL_FormalGroupPointsTorsion_three_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F WeierstrassCurve
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open ReciprocityTheory.ChartRestriction.L1.ThreeTorsionChord
open Formalism.ELL.FormalGroupPointsTorsion
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace ReciprocityTheory.ChartRestriction.L1.ThreeTorsionChord
theorem _root_.solution {x y a l x2 y2 : K} (h2 : ‖(2 : K)‖ = 1) (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) (ha : ‖a‖ < 1)
    (hl : l = (3 * x ^ 2 + a) / (2 * y)) (hx2 : x2 = l ^ 2 - x - x)
    (hy2 : y2 = -(l * (x2 - x) + y)) : ‖x2‖ < 1 ∧ ‖y2 + y‖ < 1 := by
  have hxx : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by norm_num)
  have hl1 : ‖l‖ < 1 := by
    rw [hl, norm_div, norm_mul, h2, hy, one_mul, div_one]
    exact add_lt ((mul_le_of_one three_le).trans_lt hxx) ha
  have hll : ‖l ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hl1 (by norm_num)
  have h1 : ‖x2‖ < 1 := by rw [hx2]; exact sub_lt (sub_lt hll hx) hx
  refine ⟨h1, ?_⟩
  have : y2 + y = -(l * (x2 - x)) := by rw [hy2]; ring
  rw [this, norm_neg]
  exact (mul_le_of_one hl1.le).trans_lt (sub_lt h1 hx)
end ReciprocityTheory.ChartRestriction.L1.ThreeTorsionChord
