-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocFlagPf.frame_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:20.280559+00:00
-- url     : https://prove2.me/submissions/c378ef4b-df0a-4016-8e39-292f5e29b102

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_CompanionTheory_LocFlagPf_cV_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
theorem _root_.solution (v : InfinitePlace E) (x : GlobalTheory.CuspRep.GA E n) (M : Matrix (Fin n) (Fin k) E) :
    (frame x M).map (cV v) = ((GeneralLinearGroup.map (cV v) x)⁻¹ : GL (Fin n) ℂ).val * M.map v.embedding := by
  have h : (M.map (algebraMap E (GlobalTheory.CuspRep.Ad E))).map (cV v) = M.map v.embedding := by
    ext i j
    exact cV_alg v (M i j)
  rw [frame, Matrix.map_mul, h, ← map_inv]
  rfl
end GlobalTheory.CompanionTheory.LocFlagPf
