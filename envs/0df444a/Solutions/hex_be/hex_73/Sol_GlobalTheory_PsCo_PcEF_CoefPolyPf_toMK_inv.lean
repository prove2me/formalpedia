-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.CoefPolyPf.toMK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:55.786634+00:00
-- url     : https://prove2.me/submissions/afd055fa-914e-4398-800a-13a646791e65

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
import Theorems.hex_05.hex_84.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_toMK_mul
import Theorems.hex_59.hex_55.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_toMK_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
theorem _root_.solution (x : KG ε) : toMK x⁻¹ = (toMK x)ᴴ := by
  have hu : toMK x * star (toMK x) = 1 := Matrix.mem_unitaryGroup_iff.1 x.2.1
  have h1 : toMK x⁻¹ * toMK x = 1 := by rw [← toMK_mul, inv_mul_cancel, toMK_one]
  calc toMK x⁻¹ = toMK x⁻¹ * (toMK x * star (toMK x)) := by rw [hu, Matrix.mul_one]
    _ = star (toMK x) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
end GlobalTheory.PsCo.PcEF.CoefPolyPf
