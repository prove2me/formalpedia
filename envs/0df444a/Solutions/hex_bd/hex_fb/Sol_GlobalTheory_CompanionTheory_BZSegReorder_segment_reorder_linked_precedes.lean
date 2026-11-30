-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegReorder.segment_reorder_linked_precedes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:18.110933+00:00
-- url     : https://prove2.me/submissions/36c9190b-d946-4a2e-ac58-9779db2ccce6

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
import Theorems.hex_09.hex_78.Thm_GlobalTheory_CompanionTheory_BZSegReorder_arith_end
import Theorems.hex_e0.hex_a8.Thm_GlobalTheory_CompanionTheory_BZSegReorder_exists_pair
import Theorems.hex_c7.hex_cb.Thm_GlobalTheory_CompanionTheory_BZSegReorder_descend
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSegReorder
theorem _root_.solution (hcomm : GlobalTheory.BZSeg.LUnlinkedComm k) (hswap : GlobalTheory.BZSeg.SwapProd k) {h N : ℕ} {Δ : Fin h → Segment k}
    {x : Fin h → IrrGL k} (hd : ∑ a, (x a).1 = N) (hL : ∀ i, IsLSeg (Δ i) (x i).rep)
    (hord : ∀ i j, i < j → ¬ (Δ i).Precedes (Δ j)) (hlk : ∃ i j, (Δ i).Linked (Δ j)) :
    ∃ (σ : Equiv.Perm (Fin h)) (j : ℕ) (hj : j + 1 < h) (p : j < h),
      (Δ (σ ⟨j + 1, hj⟩)).Precedes (Δ (σ ⟨j, p⟩)) ∧ Reach x hd σ := by
  obtain ⟨a, b, hab, hpre, hmin⟩ := exists_pair Δ hord hlk
  obtain ⟨q1, q2, q3, q4⟩ := arith_end (show a.1 < b.1 from hab) b.2
  obtain ⟨σ, hE, hp, hfix⟩ := descend hcomm hswap hd hL a.1 b.1 b.2
    (fun c hc h1 h2 => hmin ⟨c, hc⟩ h1 h2) (b.1 - a.1 - 1) q1
  have e1 : (⟨a.1 + 1, q2⟩ : Fin h) = ⟨b.1 - (b.1 - a.1 - 1), lt_of_le_of_lt (Nat.sub_le _ _) b.2⟩ := Fin.ext q3.symm
  have s0 : σ ⟨a.1, Nat.lt_of_succ_lt q2⟩ = a := hfix a q4
  have s1 : σ ⟨a.1 + 1, q2⟩ = b := by rw [e1]; exact hp
  refine ⟨σ, a.1, q2, Nat.lt_of_succ_lt q2, ?_, hE⟩
  rw [s0, s1]
  exact hpre
end GlobalTheory.CompanionTheory.BZSegReorder
