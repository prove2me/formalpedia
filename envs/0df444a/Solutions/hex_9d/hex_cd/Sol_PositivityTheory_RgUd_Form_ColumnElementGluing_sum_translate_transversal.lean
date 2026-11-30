-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.sum_translate_transversal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:08:25.290169+00:00
-- url     : https://prove2.me/submissions/7343129f-d9a3-48f6-92ec-fef0fda3ff2d

import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Mathlib
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixIntegralOfAddCharTraceDual
import Definitions.hex_5c.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_SumTranslateTransversal
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir MeasureTheory
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
namespace PositivityTheory.RgUd.Form.ColumnElementGluing
theorem _root_.solution {X W : Type} [AddCommGroup X] [AddCommMonoid W] (A M : AddSubgroup X)
    (T : Finset X) (hT : ∀ t ∈ T, t ∈ A) (hu : ∀ a ∈ A, ∃! t, t ∈ T ∧ a - t ∈ M) (F : X → W)
    (hF : ∀ a, ∀ d ∈ M, F (a + d) = F a) (y : X) (hy : y ∈ A) :
    ∑ t ∈ T, F (t + y) = ∑ t ∈ T, F t := by
  classical
  have hσ : ∀ t ∈ T, ∃ s, s ∈ T ∧ (t + y) - s ∈ M := fun t ht => (hu _ (A.add_mem (hT t ht) hy)).exists
  have hτ : ∀ s ∈ T, ∃ t, t ∈ T ∧ (s - y) - t ∈ M := fun s hs => (hu _ (A.sub_mem (hT s hs) hy)).exists
  choose! σ hσT hσM using hσ
  choose! τ hτT hτM using hτ
  refine Finset.sum_nbij' σ τ hσT hτT ?_ ?_ ?_
  · intro t ht
    have hs := hσT t ht
    refine (hu _ (A.sub_mem (hT _ hs) hy)).unique ⟨hτT _ hs, hτM _ hs⟩ ⟨ht, ?_⟩
    have e : σ t - y - t = -((t + y) - σ t) := by abel
    rw [e]; exact M.neg_mem (hσM t ht)
  · intro s hs
    have ht := hτT s hs
    refine (hu _ (A.add_mem (hT _ ht) hy)).unique ⟨hσT _ ht, hσM _ ht⟩ ⟨hs, ?_⟩
    have e : τ s + y - s = -((s - y) - τ s) := by abel
    rw [e]; exact M.neg_mem (hτM s hs)
  · intro t ht
    have := hF (σ t) _ (hσM t ht)
    rw [← this]; congr 1; abel
end PositivityTheory.RgUd.Form.ColumnElementGluing
