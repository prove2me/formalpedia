-- Prove2me | solution 1 for GlobalTheory.Reg.intFormSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:04.730883+00:00
-- url     : https://prove2.me/submissions/5e980244-5318-4c77-87bf-cef0b55950ef

import Mathlib
import Definitions.hex_41.hex_cc.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsAlgebraicOfTrdegEq
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_b8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspOfIntegralAll
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExtendByZeroConstMul
import Theorems.hex_fa.hex_ef.Thm_GlobalTheory_Reg_wtA_wsmul_eq
import Theorems.hex_0f.hex_29.Thm_Formalism_L2_PjFree_cusp_ofPj
import Theorems.hex_08.hex_3a.Thm_Formalism_L2_PjFree_goodEmb_iff
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Reg_exists_cusp_of_integral_all
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.Reg
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Reg
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c), ∀ (wL : WeightFamilies.Wt D j) (N : ℕ) (w : Fin N → (recB h.toLawsCore).Cusp j wL), IntFormSt h j hG w := by
  intro D T h j hj hG wL N w Z k n cf b hk hcf hb
  have hw : ∀ i, ((w i : (recB h.toLawsCore).Cusp j wL) : T.R j) ∈
      cusp (T.Q.Xo j) T.Q.c (T.U j) (wtA wL) wL.n := fun i => cutR_le T.C j wL (w i).2
  obtain ⟨g, hg, hgb⟩ := exists_cusp_of_integral_all _ _ _ _ (T.Q.Xo j) T.Q.c hG _
    (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ))
    (fun σ hσ => (Formalism.L2.PjFree.isUnf_ofPj _).2 (h.unf j hj σ ((Formalism.L2.PjFree.goodEmb_iff σ).1 hσ)))
    (wtA wL) wL.n N (fun i => ((w i : (recB h.toLawsCore).Cusp j wL) : T.R j)) (dom_wtA wL)
    (fun i => by rw [Formalism.L2.PjFree.cusp_ofPj]; exact hw i) Z k n cf b hk hcf hb
  rw [Formalism.L2.PjFree.cusp_ofPj, ← wtA_wsmul_eq] at hg
  have hg' : g ∈ cutR T.C j (wsmul k wL) := by
    rw [cutR_eq T.C hj]; exact hg
  exact ⟨⟨g, hg'⟩, hgb⟩
end GlobalTheory.Reg
