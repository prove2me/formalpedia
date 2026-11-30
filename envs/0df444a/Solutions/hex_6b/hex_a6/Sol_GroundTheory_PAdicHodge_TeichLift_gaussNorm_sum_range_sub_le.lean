-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_sum_range_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:53:35.306535+00:00
-- url     : https://prove2.me/submissions/2f692ffc-8144-4900-83e2-647735c7edbe

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_9f.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_finsetSum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (f : ℕ → T.B) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hf : ∀ n, ConvergesAt (T.coeffB (f n)) ρ) {δ : ℝ} (hδ : 0 ≤ δ) {N0 : ℕ}
    (h : ∀ n, N0 ≤ n → gaussNorm (T.coeffB (f n)) ρ ≤ δ) (m n : ℕ) (hm : N0 ≤ m) (hn : N0 ≤ n) :
    gaussNorm (T.coeffB (∑ k ∈ Finset.range m, f k - ∑ k ∈ Finset.range n, f k)) ρ ≤ δ := by
  rcases le_total n m with hnm | hmn
  · rw [← Finset.sum_Ico_eq_sub _ hnm]
    exact (T.gaussNorm_finsetSum_le _ f hρ0 hρ1 hδ fun k hk =>
      ⟨hf k, h k (hn.trans (Finset.mem_Ico.1 hk).1)⟩).2
  · rw [← neg_sub, ← Finset.sum_Ico_eq_sub _ hmn]
    obtain ⟨h1, h2⟩ := T.gaussNorm_finsetSum_le (Finset.Ico m n) f hρ0 hρ1 hδ fun k hk =>
      ⟨hf k, h k (hm.trans (Finset.mem_Ico.1 hk).1)⟩
    rw [(T.convergesAt_coeffB_neg hρ0 hρ1 h1).2]; exact h2
end GroundTheory.PAdicHodge.TeichLift
