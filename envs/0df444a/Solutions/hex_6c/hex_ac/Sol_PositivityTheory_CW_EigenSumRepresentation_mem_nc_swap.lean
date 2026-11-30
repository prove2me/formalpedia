-- Prove2me | solution 1 for PositivityTheory.CW.EigenSumRepresentation.mem_nc_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T11:22:08.996903+00:00
-- url     : https://prove2.me/submissions/926f6753-2f43-4a7b-8301-f2dd6f4eec1a

import Definitions.hex_b1.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_FunctionalCalculusLaws
import Definitions.hex_7a.hex_41.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_WordFiltrationCommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.EigenSumRepresentation
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type}
namespace PositivityTheory.CW.EigenSumRepresentation
theorem _root_.solution {p : Fin n × Fin n} (hp : p ∈ nc ε) : p.swap ∈ nc ε := by
  simp only [nc, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact Ne.symm hp
end PositivityTheory.CW.EigenSumRepresentation
