-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.det_catM_tv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:24:43.321793+00:00
-- url     : https://prove2.me/submissions/094d36f3-4c9a-4e25-9054-0b00d76a7e86

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_f0.hex_e3.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_mulC_one__3c98b5cb1bb7
import Theorems.hex_cb.hex_11.Thm_Formalism_L2_G_Pend_mulC_mul
import Theorems.hex_6b.hex_0d.Thm_Formalism_L2_G_Pend_mul_catM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {S : Type*} [CommRing S] {n : ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (l : ℕ) (i j : Fin n) (hij : i ≠ j) (c : S) (y : Matrix (Fin n) (Fin n) S) (x : Fin n → ℕ → S) :
    (catM l (Matrix.transvection i j c * y) x).det = (catM l y (mulC (Matrix.transvection i j (-c)) x)).det := by
  have h1 : x = mulC (Matrix.transvection i j c) (mulC (Matrix.transvection i j (-c)) x) := by
    rw [← mulC_mul, Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero,
      mulC_one']
  conv_lhs => rw [h1]
  rw [← mul_catM, Matrix.det_mul, Matrix.det_transvection_of_ne i j hij, one_mul]
end Formalism.L2.PairingIndexBounds.Ent
