-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.tr_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:12.19105+00:00
-- url     : https://prove2.me/submissions/8d8da060-fbc2-4850-b059-373c4693c360

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_b7.hex_d2.Thm_GlobalTheory_CompanionTheory_GelC_rd_split
import Theorems.hex_5c.hex_72.Thm_GlobalTheory_CompanionTheory_GelC_tr_T_same
import Theorems.hex_31.hex_b3.Thm_GlobalTheory_CompanionTheory_GelC_tr_T_other

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
namespace GlobalTheory.CompanionTheory.GelC
theorem _root_.solution (s : Bool) (m : ℕ) (X : Mat n) (x : Sm n V) : rd X (tr V n s m x) = tr V n s m (rd X x) := by
  rw [rd_split s X, LinearMap.add_apply, LinearMap.add_apply, map_add, tr_T_other]
  congr 1
  exact LinearMap.congr_fun (tr_T_same s m X) x
end GlobalTheory.CompanionTheory.GelC
