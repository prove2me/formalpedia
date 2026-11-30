-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.coeff_sameP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:19.383012+00:00
-- url     : https://prove2.me/submissions/2aea9895-da0f-4261-b208-f5cf1b8e7bb3

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_05.hex_bc.Thm_GlobalTheory_HodgeDegPos_coeff_lead
import Theorems.hex_43.hex_9b.Thm_GlobalTheory_HodgeDegPos_sum_sameP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (j : ℕ) (hj : j ≤ N) :
    (∏ p ∈ sameP ι N j, rootP p).coeff (Finsupp.equivFunOnFinite.symm (fibExp ι N j)) = 1 := by
  rw [← sum_sameP j hj]
  let f : ι × Fin N → Fin (Fintype.card ι) ×ₗ Fin N := fun x => toLex (Fintype.equivFin ι x.1, x.2)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa [f] using h
  refine @coeff_lead (ι × Fin N) _ _ (LinearOrder.lift' f hf) (sameP ι N j) (fun p => (p.1, p.2.1))
    (fun p => (p.1, p.2.2)) ?_
  intro p hp
  have : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp).2.1
  change f _ < f _
  simp only [f, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨trivial, this⟩
end GlobalTheory.HodgeDegPos
