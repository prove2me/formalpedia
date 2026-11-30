-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.finrank_le_of_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:07:00.766263+00:00
-- url     : https://prove2.me/submissions/b5c1a69f-08a6-44d2-bb9f-0163af6ee1fd

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
import Theorems.hex_59.hex_de.Thm_PositivityTheory_Xgn_JordanBasis_exists_span_sup_range
import Theorems.hex_12.hex_ee.Thm_PositivityTheory_Xgn_JordanBasis_span_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (π : Module.End k W) (e : ℕ) (hπ : π ^ e = 0) :
    Module.finrank k W ≤ Module.finrank k (LinearMap.ker π) * e := by
  obtain ⟨x, hx⟩ := PositivityTheory.Xgn.JordanBasis.exists_span_sup_range π _ le_rfl
  have hs := PositivityTheory.Xgn.JordanBasis.span_eq_top π e _ hπ x hx
  have := finrank_range_le_card (R := k)
    (fun q : Fin (Module.finrank k (LinearMap.ker π)) × Fin e => (π ^ (q.2 : ℕ)) (x q.1))
  rw [Set.finrank, hs] at this
  simpa using this
end PositivityTheory.Xgn.KernelRankAlgebraic
