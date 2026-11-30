-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.reidx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:09.992186+00:00
-- url     : https://prove2.me/submissions/b954b8fa-9ed3-4d73-9a79-0ead9bb78677

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_94.hex_1b.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_quad_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution {d : ℕ} {C : ℝ} (core : ∀ G : Matrix (Fin d) (Fin d) ℝ, G.PosDef → ∀ δ : ℝ, 0 < δ →
      Dual G δ → Cov G (C / δ))
    (ι : Type) [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = d) (G : Matrix ι ι ℝ)
    (hG : G.PosDef) (δ : ℝ) (hδ : 0 < δ) (hD : Dual G δ) : Cov G (C / δ) := by
  let e : ι ≃ Fin d := Fintype.equivFinOfCardEq h
  have hG' : (G.submatrix e.symm e.symm).PosDef := hG.submatrix e.symm.injective
  have hD' : Dual (G.submatrix e.symm e.symm) δ := by
    intro c hc
    rw [inv_submatrix_equiv, quad_reindex]
    have hne : (c ∘ e) ≠ 0 := by
      intro h0
      apply hc
      funext k
      simpa using congrFun h0 (e.symm k)
    exact hD _ hne
  intro p
  obtain ⟨c, hc⟩ := core _ hG' δ hδ hD' (p ∘ e.symm)
  refine ⟨c ∘ e, ?_⟩
  have e1 : p - cz (c ∘ e) = (p ∘ e.symm - cz c) ∘ e := by
    funext i
    simp [cz]
  rw [e1, ← quad_reindex e G]
  exact hc
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
