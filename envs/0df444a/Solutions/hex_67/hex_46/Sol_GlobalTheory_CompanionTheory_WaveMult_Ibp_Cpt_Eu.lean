-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.Ibp.Cpt_Eu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:38:47.735363+00:00
-- url     : https://prove2.me/submissions/576d0679-9d7d-4baa-9b9f-980835686117

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_1c.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpowTSucc
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_add
import Theorems.hex_d6.hex_86.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_smul
import Theorems.hex_ce.hex_b7.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_Rd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.Ibp
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.Ibp
theorem _root_.solution (hL : LgFacts) (s : Bool) (a b : Fin n) {f : Mat n → V} (hf : Cpt f) :
    Cpt (Eu s a b f) :=
  Cpt_smul _ (Cpt_add (Cpt_Rd hL _ hf) (Cpt_smul _ (Cpt_Rd hL _ hf)))
end GlobalTheory.CompanionTheory.WaveMult.Ibp
