-- Prove2me | solution 2 for Formalism.L2.DIV.pairBDualK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:55:58.425865+00:00
-- url     : https://prove2.me/submissions/1dd5911f-fab2-4f94-84ea-d01e4bac61fa

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Theorems.hex_98.hex_5f.Thm_Formalism_L2_DIV_pb_dual_gen
import Theorems.hex_19.hex_5a.Thm_Formalism_L2_DIV_delStd_le_nabStd
import Theorems.hex_4b.hex_54.Thm_Formalism_L2_DIV_deltaIndependence_holds
import Theorems.hex_8c.hex_86.Thm_Formalism_L2_DIV_nablaDeltaLocal_holds
import Theorems.hex_7c.hex_3e.Thm_Formalism_L2_DIV_nablaIndependence_holds
import Theorems.hex_11.hex_c4.Thm_Formalism_L2_DIV_nb_nabStd_fg
import Theorems.hex_b7.hex_9d.Thm_Formalism_L2_DIV_nb_nabStd_le_VV
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply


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
theorem _root_.solution : PairBDualStd → PairBDualK := by
  intro hStd K _ _ ι _ n lam M hM x
  have hnV : ∀ y ∈ nabStd K lam, y ∈ VV K lam := fun y hy => nb_nabStd_le_VV lam y hy
  have hdV : ∀ y ∈ delStd K lam, y ∈ VV K lam := fun y hy => hnV y (delStd_le_nabStd K lam hy)
  constructor
  · have h := pb_dual_gen lam (delStd K lam) (nabStd K lam) hdV hnV (fun y hy => (hStd K ι n lam y hy).1)
      (nb_nabStd_fg lam) (fun w M B B' hB hB' F => deltaIndependence_holds K ι n lam w M B B' hB hB' F)
      (fun M hM w B hB => (nablaDeltaLocal_holds K ι n lam M hM w B hB).1) M hM x.1 x.2
    constructor
    · intro hx y hy
      rw [pairBK_apply]
      exact h.1 hx y.1 hy y.2
    · intro hx
      refine h.2 fun y hy hyV => ?_
      have := hx ⟨y, hyV⟩ hy
      rwa [pairBK_apply] at this
  · have h := pb_dual_gen lam (nabStd K lam) (delStd K lam) hnV hdV (fun y hy => (hStd K ι n lam y hy).2)
      (Submodule.FG.of_le (nb_nabStd_fg lam) (delStd_le_nabStd K lam))
      (fun w M B B' hB hB' F => nablaIndependence_holds K ι n lam w M B B' hB hB' F)
      (fun M hM w B hB => (nablaDeltaLocal_holds K ι n lam M hM w B hB).2) M hM x.1 x.2
    constructor
    · intro hx y hy
      rw [pairBK_apply]
      exact h.1 hx y.1 hy y.2
    · intro hx
      refine h.2 fun y hy hyV => ?_
      have := hx ⟨y, hyV⟩ hy
      rwa [pairBK_apply] at this
end Formalism.L2.DIV
