-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA.word_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:20:00.426733+00:00
-- url     : https://prove2.me/submissions/b9ef3a9e-82f9-465e-99d0-490b2acec9cf

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_16.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm
import Theorems.hex_40.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_rc_loc
import Theorems.hex_31.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_smooth_fsum
import Theorems.hex_cd.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_rc_fsum
import Theorems.hex_b0.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_smooth_clm
import Theorems.hex_03.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_wordR_nil
import Theorems.hex_fb.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_wordR_cons
import Theorems.hex_9e.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_word_smooth
import Theorems.hex_b1.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_getD
import Theorems.hex_f8.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_set
import Theorems.hex_d3.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_glc_comm
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d1.hex_c2.Thm_Formalism_FourierDecayAlt_P_Qx5_smooth_clm
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
theorem _root_.solution (hS : RcSmooth) (hC : RcComm) {D : Set (Q.Mx k r)} (hD : IsOpen D)
    {J : Q.Mx k r → (Wq →L[ℂ] Wp)} (hJs : Q.SmoothLev k r (Fin.last r) D J) {A : Q.Mx k r} (hA : GLc k r A)
    (L₀ : Wq →L[ℂ] Wq) (hAJ : ∀ g ∈ Q.Glev k r (Fin.last r) ∩ D, Rc A J g = (J g).comp L₀) :
    ∀ w : List (Q.Mx k r), (∀ Z ∈ w, GLc k r Z) → ∀ g ∈ Q.Glev k r (Fin.last r) ∩ D,
      Rc A (wordR w J) g = (wordR w J g).comp L₀ +
        ∑ i ∈ Finset.range w.length, wordR (w.set i (A * w.getD i 0 - w.getD i 0 * A)) J g := by
  intro w
  induction w with
  | nil => intro _ g hg; rw [wordR_nil]; simp [hAJ g hg]
  | cons Z w ih =>
    intro hw g hg
    have hw' : ∀ Y ∈ w, GLc k r Y := fun Y hY => hw Y (List.mem_cons_of_mem _ hY)
    have hZ := hw Z List.mem_cons_self
    have hF := word_smooth hS hD hJs w hw'
    set M : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) := (ContinuousLinearMap.compL ℂ Wq Wq Wp).flip L₀ with hM
    have hMap : ∀ X : Wq →L[ℂ] Wp, M X = X.comp L₀ := fun X => rfl
    have hsm : ∀ i ∈ Finset.range w.length,
        Q.SmoothLev k r (Fin.last r) D (wordR (w.set i (A * w.getD i 0 - w.getD i 0 * A)) J) :=
      fun i _ => word_smooth hS hD hJs _ (glc_set hw' i (glc_comm hA (glc_getD hw' i)))
    have hsum := smooth_fsum (Finset.range w.length)
      (fun i => wordR (w.set i (A * w.getD i 0 - w.getD i 0 * A)) J) hsm
    have hc := hC k r _ D _ hD hF A Z hA hZ g hg
    rw [wordR_cons, eq_add_of_sub_eq hc]
    rw [rc_loc hD (f₂ := fun x => (1 : ℂ) • M (wordR w J x) +
        ∑ i ∈ Finset.range w.length, wordR (w.set i (A * w.getD i 0 - w.getD i 0 * A)) J x)
      (fun x hx => by rw [one_smul, hMap]; exact ih hw' x hx) hg hZ]
    have e1 := (hS k r _ D _ _ hD (smooth_clm hF M) hsum Z hZ).2.1 1 g hg
    beta_reduce at e1
    have e2 := (hS k r _ D _ _ hD hF hF Z hZ).2.2 _ M g hg
    beta_reduce at e2
    rw [e1, one_smul, e2, hMap, rc_fsum hS hD _ _ hsm hZ hg]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ, List.getD_cons_zero, wordR_cons]
    abel
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
