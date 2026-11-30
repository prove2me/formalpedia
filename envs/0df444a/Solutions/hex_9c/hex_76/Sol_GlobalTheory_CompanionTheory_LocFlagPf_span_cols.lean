-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocFlagPf.span_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:08.49842+00:00
-- url     : https://prove2.me/submissions/4c0bb1a0-462d-4b57-bd3e-8d1362ad5ded

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
namespace GlobalTheory.CompanionTheory.LocFlagPf
theorem _root_.solution {E : Type} [Field E] [NumberField E] {n : ℕ} (W : Submodule E (Fin n → E)) :
    W = Submodule.span E (Set.range fun j => (Module.finBasis E W j : Fin n → E)) := by
  have h := congrArg (Submodule.map W.subtype) (Module.finBasis E W).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h.symm
end GlobalTheory.CompanionTheory.LocFlagPf
