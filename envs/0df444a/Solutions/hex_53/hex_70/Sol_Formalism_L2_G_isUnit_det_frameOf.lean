-- Prove2me | solution 1 for Formalism.L2.G.isUnit_det_frameOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:12.790273+00:00
-- url     : https://prove2.me/submissions/d1d0acb5-5e85-4642-8b30-f6bfdfc675ae

import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Theorems.hex_1c.hex_d3.Thm_Formalism_L2_G_isUnit_det_block_preimage
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix MvPolynomial
open scoped TensorProduct
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {Tau : Type} [Fintype Tau] {n : ℕ}
namespace Formalism.L2.G
theorem _root_.solution (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau)
    (M : Tau → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ τ, IsUnit (M τ).det)
    (z : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) (hz : ∀ v s, IsUnit (z v s).det) (τ : Tau) :
    IsUnit (frameOf P h pos M z τ).det := by
  unfold frameOf
  rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]
  refine IsUnit.mul ?_ (isUnit_det_block_preimage P z hz _)
  rw [Matrix.det_nonsing_inv]
  exact (hM τ).ringInverse
end Formalism.L2.G
