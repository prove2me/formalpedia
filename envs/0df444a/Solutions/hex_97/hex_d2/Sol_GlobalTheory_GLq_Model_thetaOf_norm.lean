-- Prove2me | solution 1 for GlobalTheory.GLq.Model.thetaOf_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:07:07.516235+00:00
-- url     : https://prove2.me/submissions/e5ac353d-ffef-44b8-b8c8-2ac7a96c2e6e

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_GLq_Model_thetaOf_gen_pow
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Model
open Polynomial Formalism.CyclotomicNorms
variable (g : ℕ) [hg : Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
variable {g}
namespace GlobalTheory.GLq.Model
theorem _root_.solution (L : LabelDatum g) {d e : ℕ} (hd : 0 < d) (he : 0 < e) {x : Fbar g}
    (hx : x ^ (g ^ d - 1) = 1) (n : ℕ) :
    thetaOf L (d * e) x (L.gen (d * e) ^ n) =
      thetaOf L d x ((L.gen (d * e) ^ n) ^ ((g ^ (d * e) - 1) / (g ^ d - 1))) := by
  have hx' : x ^ (g ^ (d * e) - 1) = 1 := by
    obtain ⟨c, hc⟩ := N_dvd g d e
    rw [hc, pow_mul, hx, one_pow]
  rw [thetaOf_gen_pow L (Nat.mul_pos hd he) hx', ← pow_mul, Nat.mul_comm n, pow_mul,
    L.gen_norm d e hd he, thetaOf_gen_pow L hd hx]
end GlobalTheory.GLq.Model
