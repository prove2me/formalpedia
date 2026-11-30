-- Prove2me | solution 1 for GlobalTheory.SerSys.Loc.charIn_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:58:58.56441+00:00
-- url     : https://prove2.me/submissions/90aa696d-e932-47de-b77e-14a5a013b332

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Theorems.hex_b4.hex_fe.Thm_GlobalTheory_SerSys_Loc_exists_charIn
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_SerSys_Loc_charIn_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
attribute [local instance] GlobalTheory.SerSys.factTypePrime
open GlobalTheory.SerSys.Loc
open Matrix.GeneralLinearGroup
namespace GlobalTheory.SerSys.Loc
theorem _root_.solution (S : Sys g) (χ : (ZMod g)ˣ →* ℂˣ) {h : (ZMod g)[X]} (h1 : CharIn S χ 1 h) (b : ℕ) :
    CharIn S χ b (h ^ b) := by
  induction b with
  | zero =>
    obtain ⟨f, hf, hm, hd, -⟩ := exists_charIn S χ 0
    rwa [hm.natDegree_eq_zero.1 hd, ← pow_zero h] at hf
  | succ b ih => exact pow_succ h b ▸ charIn_mul S χ ih h1
end GlobalTheory.SerSys.Loc
