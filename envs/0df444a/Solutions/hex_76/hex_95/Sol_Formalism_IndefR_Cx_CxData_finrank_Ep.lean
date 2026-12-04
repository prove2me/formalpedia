-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.finrank_Ep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:54:53.942622+00:00
-- url     : https://prove2.me/submissions/22326829-87b2-4d73-96ad-66e40b084dd1

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankISupLeSum
import Theorems.hex_65.hex_56.Thm_Formalism_IndefR_Cx_finrank_le_cpt
import Theorems.hex_66.hex_67.Thm_Formalism_IndefR_Cx_finrank_iSup_le_sum
import Theorems.hex_d9.hex_67.Thm_Formalism_IndefR_Cx_finrank_iSup_eq_sum
import Theorems.hex_3f.hex_e1.Thm_Formalism_IndefR_Cx_eq_of_le_of_sum_le
import Theorems.hex_ca.hex_39.Thm_Formalism_IndefR_Cx_CxData_indep_of_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (hW : (lv (fc X.zs) b).WF) (h2 : X.H2 cr b) (h3 : X.H3 cr b) (hE : X.PartsE b) (p : Bs.Ix) :
    finrank K (X.Ep cr b p) = finrank ℂ (X.EEp p ⊓ X.EEl b : Submodule ℂ X.EE) := by
  have hEQ : ∀ q, X.Ep cr b q = (lv (fc X.zs) b).Qp Bs.μ0 q := by
    intro q; ext x; exact (h3 q x).symm
  have hle : ∀ q, finrank K (X.Ep cr b q) ≤ finrank ℂ (X.EEp q ⊓ X.EEl b : Submodule ℂ X.EE) := by
    intro q
    have := finrank_le_cpt Bs.v0.embedding (X.iC cr b Bs.μ0) h2.1 (X.EEp q) (X.Ep cr b q) (fun x hx => hx)
    rwa [h2.2.2] at this
  refine eq_of_le_of_sum_le _ _ hle ?_ p
  have hK : (lv (fc X.zs) b).dQ Bs.μ0 ≤ ∑ q, finrank K (X.Ep cr b q) := by
    have h := finrank_iSup_le_sum ((lv (fc X.zs) b).Qp Bs.μ0)
    rw [hW.Qp_top, finrank_top, Module.finrank_fin_fun] at h
    exact h.trans (Finset.sum_congr rfl fun q _ => by rw [hEQ q]).le
  have hC : ∑ q, finrank ℂ (X.EEp q ⊓ X.EEl b : Submodule ℂ X.EE) ≤ (lv (fc X.zs) b).dQ Bs.μ0 := by
    rw [← finrank_iSup_eq_sum _ (indep_of_orth _ hE.1)]
    calc finrank ℂ (⨆ q, X.EEp q ⊓ X.EEl b : Submodule ℂ X.EE) ≤ finrank ℂ (X.EEl b) :=
          Submodule.finrank_mono (iSup_le fun q => inf_le_right)
      _ = finrank ℂ (LinearMap.range (X.iC cr b Bs.μ0)) := by rw [h2.2.2]
      _ ≤ _ := (LinearMap.finrank_range_le _).trans (Module.finrank_fin_fun ℂ).le
  exact hC.trans hK
end Formalism.IndefR.Cx.CxData
