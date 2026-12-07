-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.GL2LinkedPair.sB_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:10:39.204407+00:00
-- url     : https://prove2.me/submissions/6a84c452-e4fb-45d8-8644-40413aa0cb1d

import Definitions.hex_0f.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2Intertwining
import Definitions.hex_78.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoUnramTwistOfNoInert
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTorusEigenformOfCompactTorusEigenvector
import Definitions.hex_7e.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2LinkedPair
import Theorems.hex_e0.hex_86.Thm_PositivityTheory_Rg_BcB_N3_GL2LinkedPair_deltaHalf_two
import Theorems.hex_a7.hex_2b.Thm_GlobalTheory_SmGL_deltaHalf_two
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.GL2LinkedPair
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.Rg.BcB.N3.GL2LinkedPair
theorem _root_.solution (χs : Fin 2 → kˣ →* ℂˣ) (p : parab k (points (Fin 2))) (z : ℂ) :
    sB χs p z = ((absPow k (1 / 2) (dg p 0) * absPow k (-1 / 2) (dg p 1) * χs 0 (dg p 0) * χs 1 (dg p 1) : ℂˣ) : ℂ) * z := by
  show ((deltaHalf k (fun _ : Fin 2 => Unit) (leviProj k (points (Fin 2)) p) : ℂˣ) : ℂ) •
    ofChar (torusChar χs) (dg p) z = _
  rw [deltaHalf_two, ofChar_apply, torusChar_apply, Fin.prod_univ_two, smul_eq_mul]
  push_cast
  ring
end PositivityTheory.Rg.BcB.N3.GL2LinkedPair
