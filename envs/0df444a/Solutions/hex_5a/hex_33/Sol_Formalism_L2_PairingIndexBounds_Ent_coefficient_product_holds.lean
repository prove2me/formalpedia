-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.coefficient_product_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:24.494689+00:00
-- url     : https://prove2.me/submissions/cb8cf193-3d4a-4475-a2a9-d35743c4e267

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Theorems.hex_e3.hex_88.Thm_Formalism_L2_PairingIndexBounds_Ent_dGlue_injective
import Theorems.hex_68.hex_b4.Thm_Formalism_L2_PairingIndexBounds_Ent_rename_prod_expand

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
open Formalism.L2.G.Model.TS
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution : CoefProd := by
  intro R B σ τ _ _ xm hxm H p
  classical
  rw [show (∑ b, (p b).mapDomain (xm b)) = dGlue xm p from rfl, rename_prod_expand xm H, coeff_sum]
  by_cases hp : p ∈ Fintype.piFinset fun b => (H b).support
  · rw [Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro q _ hq
      rw [coeff_monomial, if_neg (fun e => hq (dGlue_injective xm hxm e))]
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero]
    · rw [Fintype.mem_piFinset] at hp
      push Not at hp
      obtain ⟨b, hb⟩ := hp
      exact (Finset.prod_eq_zero (Finset.mem_univ b) (notMem_support_iff.mp hb)).symm
    · intro q hq
      rw [coeff_monomial, if_neg]
      intro e
      exact hp (dGlue_injective xm hxm e ▸ hq)
end Formalism.L2.PairingIndexBounds.Ent
