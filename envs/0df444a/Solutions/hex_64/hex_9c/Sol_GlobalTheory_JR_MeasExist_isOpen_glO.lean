-- Prove2me | solution 1 for GlobalTheory.JR.MeasExist.isOpen_glO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:46.597632+00:00
-- url     : https://prove2.me/submissions/6d45110e-83d8-4116-b170-f93357274846

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Theorems.hex_72.hex_07.Thm_GlobalTheory_JR_MeasExist_isOpen_intMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.MeasExist
namespace GlobalTheory.JR.MeasExist
theorem _root_.solution (r : ℕ) (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] :
    IsOpen (glO r k) := by
  have h1 := (isOpen_intMatrix r k).preimage (Units.continuous_val (M := Matrix (Fin r) (Fin r) k))
  have h2 := (isOpen_intMatrix r k).preimage (Units.continuous_coe_inv (M := Matrix (Fin r) (Fin r) k))
  convert h1.inter h2 using 1
  ext g
  simp only [glO, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, forall_and]
end GlobalTheory.JR.MeasExist
