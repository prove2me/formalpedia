-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.creVec_finsetSum
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T07:44:26.885385+00:00
-- url     : https://prove2.me/submissions/8521c685-5887-499d-b687-b57b1107e0fe

import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Theorems.hex_16.hex_eb.Thm_BookProof_QgCouplingDGammaSum_creVec_add
import Theorems.hex_8b.hex_53.Thm_BookProof_QgCouplingDGammaSum_creVec_zero
-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.creVec_finsetSum
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}


theorem solution (s : Finset ι) (f : ι → (ℕ →₀ ℂ)) (x : FockAlg) :
    creVec (∑ i ∈ s, f i) x = ∑ i ∈ s, creVec (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BookProof.QgCouplingDGammaSum.creVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, BookProof.QgCouplingDGammaSum.creVec_add, ih]

