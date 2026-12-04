-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.finrank_WpK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:10:55.589898+00:00
-- url     : https://prove2.me/submissions/06abdadf-7994-4ff9-bebf-3cab841fd18c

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
theorem _root_.solution (hp : X.H4pos) (hk : X.KForm b) (he : X.EWnorm b)
    (hT : (lv (fc X.zs) b).Types) (h5 : X.H5 cr b) (hr : X.RATth cr b) (h3w : X.H3W cr b) (hPW : X.PartsW b)
    (j : Bs.J) (p : Bs.Ix) :
    finrank K (X.WpK b j p) = finrank ℂ (X.Wp j p ⊓ LinearMap.range (X.w0C b j) : Submodule ℂ (X.W j)) := by
  have hw := X.principal_form_injective b hk he (hp.2.2 b) j
  have hu : ∀ q, finrank K (X.WpK b j q) ≤
      finrank ℂ (X.Wp j q ⊓ LinearMap.range (X.w0C b j) : Submodule ℂ (X.W j)) :=
    fun q => finrank_le_cpt Bs.v0.embedding (X.w0C b j) hw (X.Wp j q) (X.WpK b j q) (fun x hx => hx)
  have hinj : Function.Injective (X.liftMat cr b j Bs.μ0).mulVecLin := by
    intro x y hxy
    apply cpt_injective Bs.v0.embedding
    apply (h5 j Bs.μ0).1
    rw [← X.key_lift cr b h5 hr, ← X.key_lift cr b h5 hr]
    exact congrArg (fun z => X.w0C b j (cpt Bs.v0.embedding z)) hxy
  have hl : ∀ q, finrank K ((lv (fc X.zs) b).Zp j Bs.μ0 q) ≤ finrank K (X.WpK b j q) := by
    intro q
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj ((lv (fc X.zs) b).Zp j Bs.μ0 q))]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    show X.w0C b j (cpt Bs.v0.embedding ((X.liftMat cr b j Bs.μ0).mulVec x)) ∈ X.Wp j q
    rw [X.key_lift cr b h5 hr]
    exact (h3w j q x).1 hx
  have hsum : ∀ q, finrank K ((lv (fc X.zs) b).Zp j Bs.μ0 q) =
      finrank ℂ (X.Wp j q ⊓ LinearMap.range (X.w0C b j) : Submodule ℂ (X.W j)) := by
    refine eq_of_le_of_sum_le _ _ (fun q => (hl q).trans (hu q)) ?_
    have hK : (lv (fc X.zs) b).dZ j Bs.μ0 ≤ ∑ q, finrank K ((lv (fc X.zs) b).Zp j Bs.μ0 q) := by
      have h := finrank_iSup_le_sum ((lv (fc X.zs) b).Zp j Bs.μ0)
      rwa [hT j, finrank_top, Module.finrank_fin_fun] at h
    refine le_trans ?_ hK
    rw [← finrank_iSup_eq_sum _ (indep_of_orth _ (hPW j).1)]
    calc finrank ℂ (⨆ q, X.Wp j q ⊓ LinearMap.range (X.w0C b j) : Submodule ℂ (X.W j))
          ≤ finrank ℂ (LinearMap.range (X.w0C b j)) := Submodule.finrank_mono (iSup_le fun q => inf_le_right)
      _ = finrank ℂ (LinearMap.range (X.tC cr b j Bs.μ0)) := by rw [(h5 j Bs.μ0).2]
      _ = _ := by rw [LinearMap.finrank_range_of_inj (h5 j Bs.μ0).1, Module.finrank_fin_fun]
  exact le_antisymm (hu p) ((hsum p).symm.le.trans (hl p))
end Formalism.IndefR.Cx.CxData
