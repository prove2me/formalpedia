-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocFlagPf.map_cV_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:43:12.660075+00:00
-- url     : https://prove2.me/submissions/a389af57-4209-4f8b-b64a-e391382b5d0d

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.LocFlagPf
theorem _root_.solution (v : InfinitePlace E) (u : GL (Fin n) (GlobalTheory.CuspRep.Cinf E)) :
    GeneralLinearGroup.map (cV v) (GlobalTheory.CuspRep.infGL E n u) =
      GeneralLinearGroup.map (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) v) u := by
  ext i j
  exact congrArg (fun w : GL (Fin n) (GlobalTheory.CuspRep.Cinf E) => (w.val i j) v) (GlobalTheory.CuspRep.pInf_infGL (E := E) u)
end GlobalTheory.CompanionTheory.LocFlagPf
