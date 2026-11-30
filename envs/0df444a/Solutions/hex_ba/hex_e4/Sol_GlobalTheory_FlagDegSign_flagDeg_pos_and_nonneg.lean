-- Prove2me | solution 1 for GlobalTheory.FlagDegSign.flagDeg_pos_and_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:23.268272+00:00
-- url     : https://prove2.me/submissions/da380946-bbb0-4843-8cd5-dbf31687cc65

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
import Theorems.hex_ea.hex_d5.Thm_GlobalTheory_FlagDegSign_flagDeg_eq
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_FlagDegSign_multinomial_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagDegSign
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagDegSign
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (lam : ι → Fin N → ℝ) :
    (RegDom lam → 0 < flagDeg ι N lam) ∧ (Dom lam → 0 ≤ flagDeg ι N lam) := by
  rw [flagDeg_eq]
  refine ⟨fun h => mul_pos multinomial_pos ?_, fun h => mul_nonneg multinomial_pos.le ?_⟩
  · exact Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      sub_pos.2 (h τ i j (by simpa using hj))
  · exact Finset.prod_nonneg fun τ _ => Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      sub_nonneg.2 (h τ i j (le_of_lt (by simpa using hj)))
end GlobalTheory.FlagDegSign
