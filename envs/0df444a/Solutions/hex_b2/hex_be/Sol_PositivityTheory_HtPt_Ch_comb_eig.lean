-- Prove2me | solution 1 for PositivityTheory.HtPt.Ch.comb_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:43:13.896989+00:00
-- url     : https://prove2.me/submissions/4daa41cf-a7bf-4f39-b413-b84ef84b1e12

import Mathlib
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Definitions.hex_1b.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChSplit
import Theorems.hex_e4.hex_ca.Thm_PositivityTheory_HtPt_Ch_mem_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch
namespace PositivityTheory.HtPt.Ch
theorem _root_.solution {K O V k : Type} [Field K] [Field k] [Algebra k K] [AddCommGroup V] [Module K V]
    (ρ : O → V →ₗ[K] V) (χ : O → k) {x : V} (hx : x ∈ eig ρ fun a => algebraMap k K (χ a))
    {m : ℕ} (c : Fin m → k) (a : Fin m → O) :
    ∑ j, algebraMap k K (c j) • ρ (a j) x = algebraMap k K (∑ j, c j * χ (a j)) • x := by
  have h := (mem_eig ρ _ x).1 hx
  simp only [h, smul_smul, ← map_mul, ← Finset.sum_smul, ← map_sum]
end PositivityTheory.HtPt.Ch
