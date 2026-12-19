-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.real_of_skeleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:04:13.091144+00:00
-- url     : https://prove2.me/submissions/17cd295e-37d0-40c7-82fb-831919f2e7c3

import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
import Definitions.hex_30.hex_c3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrfcApplyWordAppendSingle
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Theorems.hex_3c.hex_1b.Thm_Formalism_CohomologicalDescent_LR_delL_stable
import Theorems.hex_aa.hex_2a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_third_form_holds
import Theorems.hex_1b.hex_e9.Thm_Formalism_CohomologicalDescent_LR_concl
import Theorems.hex_e1.hex_29.Thm_Formalism_CohomologicalDescent_LR_dominant_xi
import Theorems.hex_4f.hex_ed.Thm_Formalism_CohomologicalDescent_LR_expL_real
import Theorems.hex_08.hex_75.Thm_Formalism_CohomologicalDescent_LR_lrc_intQ_apply
import Theorems.hex_70.hex_d7.Thm_Formalism_CohomologicalDescent_LR_mem_dual
import Theorems.hex_60.hex_6b.Thm_Formalism_CohomologicalDescent_LR_real_contragredient
import Theorems.hex_52.hex_dc.Thm_Formalism_CohomologicalDescent_LR_real_generated
import Theorems.hex_ec.hex_5a.Thm_Formalism_CohomologicalDescent_LR_real_nondegenerate
import Theorems.hex_55.hex_e0.Thm_Formalism_CohomologicalDescent_LR_wt_of_hom
import Theorems.hex_c6.hex_1a.Thm_Formalism_CohomologicalDescent_LR_xiOf_depth2
import Theorems.hex_18.hex_b8.Thm_Formalism_CohomologicalDescent_LR_zl_unit
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution : RealOfSkeleton := by
  intro hC _hL hP hCol l p q w lam2 ξ hl ha hb hξ i' eL heL i μ hd hd2 x hx
  obtain ⟨hxN, hxμ⟩ := hx
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule] at hxμ
  have hx' : intQ _ _ x ∈ dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2) := by
    rw [lrc_intQ_apply]
    exact dualWeylMap ℤ ℚ (Int.castRingHom ℚ) _ _ _ x hxN
  have inputs : LemmaDInputs3 (rationalBlockModuleSetting p q w lam2) (formB p q w lam2) i w lam2 (DelLR l hl p q w lam2)
      (xiOf ξ) (lamOf p q w lam2) (l : Zl l) eL i' :=
    { scalar := rfl
      le_w := hb
      contra := real_contragredient p q w lam2
      generated := real_generated p q w lam2 ha hb
      nondeg := real_nondegenerate p q w lam2
      stable := delL_stable l hl p q w lam2
      pieri := hP p q w lam2 ha hb i
      columns := fun tau htau => hCol p q w lam2 ha hb i tau (by simpa using htau)
      dominant := dominant_xi ξ hξ
      expL := expL_real hC l hl p q w lam2 ha hb ξ i' eL heL }
  have hdep : ∑ α : Fin p, (fun a => ((μ (idx p q a) : ℕ) : ℤ)) (Sum.inl α) + (i : ℤ) =
      (Fintype.card (Fin p) : ℤ) * (w : ℤ) := by
    simp only [Fintype.card_fin]
    have := hd
    unfold LD.IsDepth at this
    exact_mod_cast this
  have hxi : xiOf ξ (lamOf p q w lam2 - fun a => ((μ (idx p q a) : ℕ) : ℤ)) ≤ i' :=
    calc xiOf ξ (lamOf p q w lam2 - fun a => ((μ (idx p q a) : ℕ) : ℤ)) = LD.depth2 ξ (LD.blockWt p q w lam2) μ :=
          xiOf_depth2 ξ _ μ
      _ ≤ i' := hd2
  have h := depth_skeleton_third_form_holds (Zl l) ℚ (VQ p q w lam2) (Fin p) q (rationalBlockModuleSetting p q w lam2) (formB p q w lam2) i w
    lam2 (DelLR l hl p q w lam2) (xiOf ξ) (lamOf p q w lam2) l eL i' hl (zl_unit hl) inputs
    (fun a => ((μ (idx p q a) : ℕ) : ℤ)) hdep hxi ⟨intQ _ _ x, hx'⟩ (mem_dual l hl p q w lam2 ha hb x hxN hx')
    (wt_of_hom p q w lam2 x hx' μ hxμ)
  rw [Fintype.card_fin] at h
  exact concl l hl p q w lam2 x hx' _ h.1
end Formalism.CohomologicalDescent.LR
