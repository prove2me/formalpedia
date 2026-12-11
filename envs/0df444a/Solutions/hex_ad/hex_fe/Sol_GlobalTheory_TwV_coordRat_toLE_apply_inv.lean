-- Prove2me | solution 1 for GlobalTheory.TwV.coordRat_toLE_apply_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T04:57:45.191152+00:00
-- url     : https://prove2.me/submissions/808544ff-6bed-4723-9bb4-78b66075fa8f

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_2a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChangeIntertwinesRationalIsometries
import Theorems.hex_f1.hex_4d.Thm_GlobalTheory_TwV_coordRat_toLE_mul
import Theorems.hex_cb.hex_f0.Thm_Formalism_MainNotions_G_KAat_toLE_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwV
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}
namespace GlobalTheory.TwV
theorem _root_.solution (g : GL (Fin N) E) (v : Fin N → E) : toLE g (toLE g⁻¹ v) = v := by
  rw [← coordRat_toLE_mul, mul_inv_cancel, toLE_apply, Units.val_one, Matrix.one_mulVec]
end GlobalTheory.TwV
