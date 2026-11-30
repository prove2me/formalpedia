-- Prove2me | solution 1 for GlobalTheory.TensorHW.eig_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:56.65522+00:00
-- url     : https://prove2.me/submissions/bbb80f9f-1dfb-44c5-b045-cbf5f3aefce6

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_TensorHW_isKC_diag
import Theorems.hex_00.hex_08.Thm_GlobalTheory_TensorHW_lie_apply
import Theorems.hex_7e.hex_2e.Thm_GlobalTheory_TensorHW_diag_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.TensorHW
theorem _root_.solution {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct act) (c : Ix p q → ℂ)
    {a b : Ix p q} (hab : sameBlock a b) {t : ℂ} {y : V}
    (hy : y ∈ Module.End.eigenspace (act (Matrix.diagonal c)) t) :
    act (Eab a b) y ∈ Module.End.eigenspace (act (Matrix.diagonal c)) (t + (c a - c b)) := by
  rw [Module.End.mem_eigenspace_iff] at hy ⊢
  rw [lie_apply hL (isKC_diag c) (isKC_Eab hab), diag_comm, hy, map_smul, map_smul,
    LinearMap.smul_apply, add_smul]
end GlobalTheory.TensorHW
