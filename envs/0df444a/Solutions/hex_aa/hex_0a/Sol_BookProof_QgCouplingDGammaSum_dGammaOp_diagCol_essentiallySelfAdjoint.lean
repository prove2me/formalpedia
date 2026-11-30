-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T07:42:08.231319+00:00
-- url     : https://prove2.me/submissions/0f9f1834-938e-437a-82cd-11253b101291

import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Theorems.hex_4e.hex_5f.Thm_BookProof_NavierStokesFlow_IkebeKato_essentiallySelfAdjointOn_finiteModes_of_farisLavine_bounds
import Theorems.hex_9f.hex_bf.Thm_BookProof_NavierStokesFlow_IkebeKato_diagMax_symmetricOn
import Theorems.hex_bf.hex_66.Thm_BookProof_QgCouplingDGammaSum_dGammaOp_diagCol_eq
import Theorems.hex_ea.hex_40.Thm_BookProof_QgCouplingDGammaSum_dGammaOp_finsetSum_col_eq
-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_essentiallySelfAdjoint
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}
theorem h44qg_esa_diag {κ : Type*} (c : κ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    EssentiallySelfAdjointOn (lpFiniteModes κ)
      ((diagMax c).comp (Submodule.inclusion (finiteModes_le_maxDom c))) := by
  refine BookProof.NavierStokesFlow.IkebeKato.essentiallySelfAdjointOn_finiteModes_of_farisLavine_bounds
    c hc (diagMax c) 1 0 0 (BookProof.NavierStokesFlow.IkebeKato.diagMax_symmetricOn c) le_rfl
    (fun x => by simp) (fun x => by simp [commForm])

theorem h44qg_esa_dGammaDiag {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp (BookProof.QgCouplingDGammaSum.diagCol lam)) := by
  rw [BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq]
  exact h44qg_esa_diag _ (fun α => Finset.sum_nonneg fun k _ => mul_nonneg (hlam k) (Nat.cast_nonneg _))

theorem solution {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp (BookProof.QgCouplingDGammaSum.diagCol lam)) := by
  exact h44qg_esa_dGammaDiag hlam

