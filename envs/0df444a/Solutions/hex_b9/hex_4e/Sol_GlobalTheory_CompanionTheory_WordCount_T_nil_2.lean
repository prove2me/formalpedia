-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WordCount.T_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:19:20.530917+00:00
-- url     : https://prove2.me/submissions/09f9b79e-6eba-4f74-ad0a-9342fea6eecd

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordCount
variable {α : Type*}
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → List α) : T [] E = if ∀ i, E i = [] then 1 else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
