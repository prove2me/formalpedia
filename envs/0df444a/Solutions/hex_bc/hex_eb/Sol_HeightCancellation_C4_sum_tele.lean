-- Prove2me | solution 1 for HeightCancellation.C4.sum_tele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:05:46.131492+00:00
-- url     : https://prove2.me/submissions/3d50d521-b994-4796-8d33-e9e317f722e2

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
variable {p q : ℕ}
namespace HeightCancellation.C4
theorem _root_.solution {N : ℕ} (f : ℕ → ℝ) (i : Fin N) :
    ∑ m ∈ Finset.Iic i, (f ((m : ℕ) + 1) - f m) = f (i + 1) - f 0 := by
  rw [← Finset.sum_range_sub f]
  refine Finset.sum_bij (fun m _ => (m : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Iic.1 hm)))
  · intro a _ b _ h
    exact Fin.ext h
  · intro n hn
    have h1 := Finset.mem_range.1 hn
    have h2 := i.2
    exact ⟨⟨n, by omega⟩, Finset.mem_Iic.2 (show n ≤ (i : ℕ) by omega), rfl⟩
end HeightCancellation.C4
