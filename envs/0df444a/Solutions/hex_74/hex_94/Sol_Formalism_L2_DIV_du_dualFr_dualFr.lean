-- Prove2me | solution 1 for Formalism.L2.DIV.du_dualFr_dualFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:29:08.156157+00:00
-- url     : https://prove2.me/submissions/17df97f8-783e-48fc-be41-98b85b11a835

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_eb.hex_25.Thm_Formalism_L2_DIV_du_DB
import Theorems.hex_32.hex_58.Thm_Formalism_L2_DIV_du_expand_right
import Theorems.hex_c0.hex_8e.Thm_Formalism_L2_DIV_du_smul_of_mem_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hBA : BasisAtEx) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    dualFr (dualFr M) = M := by
  obtain ⟨m, x, φ, hx, hφ, h⟩ := du_DB hBA M hM
  apply le_antisymm
  · intro y hy
    rw [du_expand_right x φ h y]
    refine Submodule.sum_mem _ fun i _ => du_smul_of_mem_one _ ?_ (hx i)
    rw [dotProduct_comm]
    exact hy _ (hφ i)
  · intro y hy φ' hφ'
    rw [dotProduct_comm]
    exact hφ' y hy
end Formalism.L2.DIV
