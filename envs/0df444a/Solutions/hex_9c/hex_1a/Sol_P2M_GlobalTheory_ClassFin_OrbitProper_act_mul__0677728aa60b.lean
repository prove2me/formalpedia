-- Prove2me | solution 1 for P2M_GlobalTheory_ClassFin_OrbitProper_act_mul__0677728aa60b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:37:49.634883+00:00
-- url     : https://prove2.me/submissions/9291f954-ba5d-41a1-acd9-dbcbc0b30043

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
import Theorems.hex_58.hex_7d.Thm_P2M_GlobalTheory_ClassFin_OrbitProper_tpow_mul__8dca4ceb42f7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.OrbitProper
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (d : Fin m → ℕ)
omit [DecidableEq ι]
namespace GlobalTheory.ClassFin.OrbitProper
theorem _root_.solution (t : TIdx ι d → ℂ) (y z : Matrix ι ι ℂ) :
    act d t (y * z) = act d (act d t y) z := by
  funext k
  simp only [act, tpow_mul', ← Matrix.vecMul_vecMul]
end GlobalTheory.ClassFin.OrbitProper
