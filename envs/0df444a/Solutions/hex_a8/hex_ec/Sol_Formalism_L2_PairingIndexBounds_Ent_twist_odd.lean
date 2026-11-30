-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.twist_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:12.292657+00:00
-- url     : https://prove2.me/submissions/3521d42a-1eba-4fd4-949a-4135aeb7a239

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_1b.hex_62.Thm_Formalism_L2_PairingIndexBounds_Ent_catM_odd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (a b : Fin n) (hab : a ≠ b) (c : ℕ) (h : Fin c → ℕ) :
    map (rowGen R (n := n) a b).toRingHom (hvO (gX R n) (gY R n) c h) =
      eval₂ ((C : Polynomial (MvPolynomial (Fin n × Fin n) R) →+* MvPolynomial (ℕ × Fin n) _).comp Polynomial.C)
        (fun v => map (Polynomial.mapRingHom (algebraMap R (MvPolynomial (Fin n × Fin n) R))) (psiO R a b v))
        (hvO (gX R n) (gY R n) c h) := by
  unfold hvO
  rw [← coe_eval₂Hom, map_prod, map_prod]
  exact Finset.prod_congr rfl fun k _ => catM_odd a b hab (h k)
end Formalism.L2.PairingIndexBounds.Ent
