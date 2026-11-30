-- Prove2me | solution 1 for GlobalTheory.ExtremalGen.eig_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:46:38.359374+00:00
-- url     : https://prove2.me/submissions/686e79a9-40c0-4ccd-b8a6-ca1d40ca3294

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_b0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixUnitStableSubspaceOfExtremal
import Theorems.hex_c4.hex_1a.Thm_GlobalTheory_ExtremalGen_lie_apply
import Theorems.hex_7e.hex_2e.Thm_GlobalTheory_TensorHW_diag_comm
import Theorems.hex_00.hex_08.Thm_GlobalTheory_TensorHW_lie_apply
import Theorems.hex_53.hex_73.Thm_GlobalTheory_TensorHW_mem_wt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExtremalGen
open GlobalTheory.TensorHW (mem_wt diag_comm)
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.ExtremalGen
theorem _root_.solution {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsLieAct act) (c : Ix p q → ℂ)
    (a b : Ix p q) {t : ℂ} {y : V}
    (hy : y ∈ Module.End.eigenspace (act (Matrix.diagonal c)) t) :
    act (Eab a b) y ∈ Module.End.eigenspace (act (Matrix.diagonal c)) (t + (c a - c b)) := by
  rw [Module.End.mem_eigenspace_iff] at hy ⊢
  rw [lie_apply hL, diag_comm, hy, map_smul, map_smul, LinearMap.smul_apply, add_smul]
end GlobalTheory.ExtremalGen
