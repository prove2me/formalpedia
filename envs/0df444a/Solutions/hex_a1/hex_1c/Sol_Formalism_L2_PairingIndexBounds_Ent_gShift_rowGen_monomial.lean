-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.gShift_rowGen_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:45:49.764925+00:00
-- url     : https://prove2.me/submissions/086760a2-041c-4c6c-b2e2-598557ce73bb

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_9b.hex_38.Thm_Formalism_L2_PairingIndexBounds_Ent_gShift_mul
import Theorems.hex_25.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Ent_gShift_pow
import Theorems.hex_cb.hex_08.Thm_Formalism_L2_PairingIndexBounds_Ent_gShift_prod
import Theorems.hex_b4.hex_4b.Thm_Formalism_L2_PairingIndexBounds_Ent_gShift_algebraMap
import Theorems.hex_70.hex_6b.Thm_Formalism_L2_PairingIndexBounds_Ent_gShift_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
variable {r : ℕ} (ht : Fin r → ℤ)
variable {ht}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (R : Type*) [CommRing R] {n : ℕ} (a b : Fin r)
    (d : Fin r × Fin n →₀ ℕ) (c : R) :
    GShift ht (rowGen R a b (monomial d c)) (Finsupp.weight (htW ht n) d) (ht a - ht b) := by
  unfold rowGen
  rw [aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum d _)]
  refine gShift_mul (gShift_algebraMap c _) ?_
  unfold Finsupp.prod Finsupp.sum
  exact gShift_prod _ _ _ _ fun v _ => gShift_pow (gShift_gen a b v) _
end Formalism.L2.PairingIndexBounds.Ent
