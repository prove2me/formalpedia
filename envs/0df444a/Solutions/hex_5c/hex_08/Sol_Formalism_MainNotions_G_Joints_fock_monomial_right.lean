-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.fock_monomial_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:21:37.059727+00:00
-- url     : https://prove2.me/submissions/8ede6a49-2afb-491f-9228-d954d11a299a

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_dc.hex_d5.Thm_Formalism_MainNotions_G_Joints_fock_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {σ : Type*}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    fock F (monomial m 1) = F.coeff m * (expFact m : K) := by
  rw [fock_eq_sum F _ (insert m F.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single_of_mem m (Finset.mem_insert_self _ _)]
  · rw [coeff_monomial, if_pos rfl, mul_one]
  · intro m' _ hne
    rw [coeff_monomial, if_neg (Ne.symm hne), mul_zero, zero_mul]
end Formalism.MainNotions.G.Joints
