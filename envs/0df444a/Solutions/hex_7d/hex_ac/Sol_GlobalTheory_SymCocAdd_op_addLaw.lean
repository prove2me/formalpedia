-- Prove2me | solution 1 for GlobalTheory.SymCocAdd.op_addLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:17.238634+00:00
-- url     : https://prove2.me/submissions/2d6d844c-fa7f-4061-af83-d4bc4f571546

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmCocycleApplyFinsetSumStatement
import Definitions.hex_5b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleAdditiveEqCoboundaryAdd
import Theorems.hex_92.hex_bd.Thm_GlobalTheory_SymCocAdd_hs2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.SymCocAdd
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.SymCocAdd
theorem _root_.solution {τ : Type} {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) : op (addLaw R d) u v = u + v := by
  funext i
  unfold op addLaw at2
  rw [subst_add (hs2 hu hv), subst_X (hs2 hu hv), subst_X (hs2 hu hv)]
  rfl
end GlobalTheory.SymCocAdd
