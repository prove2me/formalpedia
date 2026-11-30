-- Prove2me | solution 1 for GlobalTheory.FlagPoly.sum_inv_smul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:43:46.348885+00:00
-- url     : https://prove2.me/submissions/aba89c1a-db6a-4237-9972-9320dcb4ea0a

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution {ι G : Type} [Group G] [Fintype G] [MulAction G ι]
    [MulAction.IsPretransitive G ι] (f : ι → ℝ) :
    ∃ a : ℝ, ∀ τ : ι, ∑ g : G, f (g⁻¹ • τ) = a := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨τ₀⟩⟩
  · exact ⟨0, fun τ => h.elim τ⟩
  refine ⟨∑ g : G, f (g⁻¹ • τ₀), fun τ => ?_⟩
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G τ₀ τ
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [smul_smul]
end GlobalTheory.FlagPoly
