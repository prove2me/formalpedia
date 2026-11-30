-- Prove2me | solution 1 for P2M_GlobalTheory_ClassFin_OrbitProper_act_one__05e3a5da02c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:39:54.044435+00:00
-- url     : https://prove2.me/submissions/320523ff-0b2d-4556-92bf-bd71edfd4d90

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
import Theorems.hex_fd.hex_3b.Thm_P2M_GlobalTheory_ClassFin_OrbitProper_tpow_one__49c03cd7776c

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
namespace GlobalTheory.ClassFin.OrbitProper
theorem _root_.solution (t : TIdx ι d → ℂ) : act d t 1 = t := by
  funext k
  simp [act, tpow_one']
end GlobalTheory.ClassFin.OrbitProper
