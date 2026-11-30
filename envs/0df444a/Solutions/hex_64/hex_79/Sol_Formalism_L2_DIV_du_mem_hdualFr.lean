-- Prove2me | solution 1 for Formalism.L2.DIV.du_mem_hdualFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:46:10.651265+00:00
-- url     : https://prove2.me/submissions/f66de57a-02bb-4546-b535-81447c7bb2e9

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_92.hex_0b.Thm_Formalism_L2_DIV_du_mem_dualFr_tl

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
variable [StarRing K]
namespace Formalism.L2.DIV
theorem _root_.solution (G : Matrix (Fin n) (Fin n) K) (M : Submodule (𝓞 K) (Fin n → K)) (x : Fin n → K) :
    x ∈ hdualFr G M ↔ G *ᵥ x ∈ dualFr (du_tl (starRingEnd K) M) := by
  rw [du_mem_dualFr_tl]
  constructor
  · intro h y hy
    rw [dotProduct_comm]
    exact h y hy
  · intro h y hy
    have := h y hy
    rw [dotProduct_comm] at this
    exact this
end Formalism.L2.DIV
