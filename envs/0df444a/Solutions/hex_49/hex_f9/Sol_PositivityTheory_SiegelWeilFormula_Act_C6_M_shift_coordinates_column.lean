-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C6.M.shift_coordinates_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:24.154914+00:00
-- url     : https://prove2.me/submissions/6435935d-f156-4758-83e3-2070a328ad4b

import Definitions.hex_11.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_UpperBlockRankOneUpdate
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
import Theorems.hex_e2.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.SiegelWeilFormula.Act.C4.Bq
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6 PositivityTheory.SiegelWeilFormula.Act.C6.M
variable {R : Type} [CommRing R] (s : R →+* R) (e : R) {n : ℕ} (i₀ : Fin n)
variable {s e i₀}
namespace PositivityTheory.SiegelWeilFormula.Act.C6.M
theorem _root_.solution {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hN : NQ (Sum.inl i₀) (Sum.inr i₀) M)
    (W : Fin n ⊕ Fin n → R) : ∑ r, M r (Sum.inl i₀) * W r = W (Sum.inl i₀) := by
  have h : ∀ r, M r (Sum.inl i₀) = if r = Sum.inl i₀ then 1 else 0 := fun r => by
    rw [NQ.apply hN (Or.inl rfl), Matrix.one_apply]
  simp_rw [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end PositivityTheory.SiegelWeilFormula.Act.C6.M
