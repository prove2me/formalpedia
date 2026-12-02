-- Prove2me | solution 1 for Formalism.L2.DIV.dualFrHdual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:29.81901+00:00
-- url     : https://prove2.me/submissions/88222bbf-720a-405c-b9d0-0e4f7ea96ed0

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_2d.hex_d1.Thm_Formalism_L2_DIV_du_tl_lattice
import Theorems.hex_74.hex_94.Thm_Formalism_L2_DIV_du_dualFr_dualFr
import Theorems.hex_5e.hex_eb.Thm_Formalism_L2_DIV_du_dualFr_tl
import Theorems.hex_02.hex_64.Thm_Formalism_L2_DIV_du_transpose_dot
import Theorems.hex_64.hex_79.Thm_Formalism_L2_DIV_du_mem_hdualFr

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
namespace Formalism.L2.DIV
theorem _root_.solution (hBA : BasisAtEx) : DualFrHdual := by
  intro K _ _ _ n G M _ hG hM
  have hc : Submodule.IsLattice K (du_tl (starRingEnd K) M) := du_tl_lattice _ M hM
  ext x
  rw [du_mem_hdualFr, ← du_dualFr_tl hBA _ M hM, du_dualFr_dualFr hBA _ hc]
  rw [← du_dualFr_dualFr hBA _ hc]
  constructor
  · intro h z hz
    have h1 := h _ ((du_mem_hdualFr G M z).1 hz)
    rwa [du_transpose_dot, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec] at h1
  · intro h ζ hζ
    rw [du_transpose_dot]
    refine h _ ((du_mem_hdualFr G M _).2 ?_)
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
end Formalism.L2.DIV
