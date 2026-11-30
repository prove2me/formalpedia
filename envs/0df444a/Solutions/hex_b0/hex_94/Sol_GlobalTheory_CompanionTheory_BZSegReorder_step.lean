-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegReorder.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:13:26.958929+00:00
-- url     : https://prove2.me/submissions/2e80d3f1-0c7c-4a75-889e-c5776d34bf4a

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
import Theorems.hex_40.hex_e6.Thm_GlobalTheory_CompanionTheory_BZSegReorder_ntrans
import Theorems.hex_6a.hex_1d.Thm_GlobalTheory_CompanionTheory_BZSegReorder_equiv_of_eq
import Theorems.hex_05.hex_64.Thm_GlobalTheory_CompanionTheory_BZSegReorder_step0
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
    {x : Fin h → IrrGL k} (hd : ∑ a, (x a).1 = N) (hL : ∀ i, IsLSeg (Δ i) (x i).rep) (σ : Equiv.Perm (Fin h))
    (hσ : Reach x hd σ) (j : ℕ) (hj : j + 1 < h) (p : j < h)
    (hu : ¬ (Δ (σ ⟨j, p⟩)).Linked (Δ (σ ⟨j + 1, hj⟩))) :
    Reach x hd (σ * Equiv.swap (⟨j, p⟩ : Fin h) ⟨j + 1, hj⟩) := by
  intro hd'
  have h1 : ∑ a, (x (σ a)).1 = N := (Equiv.sum_comp σ (fun a => (x a).1)).trans hd
  have h2 : ∑ a, (x (σ (Equiv.swap (⟨j, p⟩ : Fin h) ⟨j + 1, hj⟩ a))).1 = N :=
    (Equiv.sum_comp (Equiv.swap (⟨j, p⟩ : Fin h) ⟨j + 1, hj⟩) (fun a => (x (σ a)).1)).trans h1
  have F := step0 hcomm hswap (fun a => Δ (σ a)) (fun a => x (σ a)) h1 (fun i => hL (σ i)) j hj p hu h2
  have G := equiv_of_eq (N := N) (y := fun a => x (σ (Equiv.swap (⟨j, p⟩ : Fin h) ⟨j + 1, hj⟩ a)))
    (y' := x ∘ ⇑(σ * Equiv.swap (⟨j, p⟩ : Fin h) ⟨j + 1, hj⟩)) rfl h2 hd'
  have E := equiv_of_eq (N := N) (y := x ∘ σ) (y' := fun a => x (σ a)) rfl h1 h1
  exact ntrans (ntrans (ntrans (hσ h1) E) F) G
end GlobalTheory.CompanionTheory.BZSegReorder
