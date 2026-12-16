-- Prove2me | solution 1 for GlobalTheory.JSW.ShiftWhit.conj_tD_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:54.720411+00:00
-- url     : https://prove2.me/submissions/3d982d83-9cd2-4622-96ad-108665737dcb

import Mathlib
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerEqZeroOfNotAntitoneStatement
import Definitions.hex_5b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalWhittakerDiagonalShiftRamifiedCharacter
import Theorems.hex_61.hex_d2.Thm_P2M_GlobalTheory_JSW_ShiftWhit_val_tD__abc9298b7e10
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.ShiftWhit
open GlobalTheory.IwaCell
variable {k : Type} [Field k] {n : ℕ}
namespace GlobalTheory.JSW.ShiftWhit
theorem _root_.solution (ϖ : kˣ) (c : Fin n → ℤ) (u : GL (Fin n) k) (i j : Fin n) :
    ((tD ϖ c * u * tD ϖ (-c) : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j =
      ((ϖ ^ c i : kˣ) : k) * (u : Matrix (Fin n) (Fin n) k) i j * ((ϖ ^ (-c) j : kˣ) : k) := by
  rw [Units.val_mul, Units.val_mul, val_tD', val_tD', Matrix.mul_diagonal, Matrix.diagonal_mul]
end GlobalTheory.JSW.ShiftWhit
