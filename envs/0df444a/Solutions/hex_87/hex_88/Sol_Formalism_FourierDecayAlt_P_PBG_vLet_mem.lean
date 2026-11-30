-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.vLet_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:35:53.472053+00:00
-- url     : https://prove2.me/submissions/5c408501-0a0a-4a07-8d4c-80cd56c373d5

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_55.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieDecompositionLocal
import Definitions.hex_83.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermIdentity
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Theorems.hex_fb.hex_25.Thm_Formalism_FourierDecayAlt_P_PBG_qminor_agree
import Theorems.hex_b1.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_starC
import Theorems.hex_fd.hex_34.Thm_P2M_Formalism_FourierDecayAlt_P_PBG_contDiff_det__9a2729db1f7b
import Theorems.hex_45.hex_17.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_Dmin
import Theorems.hex_85.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBG_loc_smulFun
import Theorems.hex_d4.hex_59.Thm_Formalism_FourierDecayAlt_P_PBG_loc_invsmul
import Theorems.hex_eb.hex_5d.Thm_Formalism_FourierDecayAlt_P_PBG_loc_sum
import Theorems.hex_31.hex_d6.Thm_Formalism_FourierDecayAlt_P_PBG_inv_GV
import Theorems.hex_90.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBG_isOpen_Sd
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val


attribute [local fun_prop] Formalism.FourierDecayAlt.P.PBG.contDiff_starC

set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.LieDecompositionLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (z z' : Fin (2 * r + k + 1) → ℂ) (j : ℕ) (hj : j ≤ r)
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (l : C.Letter) (e : Fin 2) (h : Wsm (E := E) (Sd z z' j hj)) :
    D.vLet k r z z' j hj l e h.1 ∈ Wsm (E := E) (Sd z z' j hj) := by
  intro g₀ hg hgG
  have hU₀ := isOpen_Sd z z' j hj
  by_cases h10 : e = 1 ∧ j = 0
  · have e0 : D.vLet k r z z' j hj l e h.1 = fun _ => 0 := by funext g; simp [D.vLet, if_pos h10]
    rw [e0]; exact loc_zero' g₀
  have hm : j - (e : ℕ) ≤ r := by omega
  rcases l with ⟨b, y⟩
  cases b
  · let Q : (Fin (j - (e : ℕ)) → Fin (2 * r + k + 1)) → Wsm (E := E) (Sd z z' j hj) := fun B =>
      (qminor (fun a b => EHt (E := E) (Sd z z' j hj) hU₀ a b) B (C3.sR k r (j - (e : ℕ)) hm)
        ((y : ℂ) - ((2 * r + k : ℕ) : ℂ) / 2 + ((j - (e : ℕ) : ℕ) : ℂ) - 1)) h
    let ψ : (Fin (j - (e : ℕ)) → Fin (2 * r + k + 1)) → Mat k r → ℂ := fun B g =>
      (Matrix.of fun a l : Fin (j - (e : ℕ)) =>
        ((Hpk k r * gᴴ * Hpk k r) *ᵥ bvec (eI k r (Fin.castLE hm a))) (B l)).det
    have hψ : ∀ B, ContDiff ℝ ⊤ (ψ B) := by
      intro B
      apply contDiff_det'
      intro a l
      simp only [Matrix.of_apply, mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply]
      fun_prop
    let S : Mat k r → E := fun g => ∑ B : Fin (j - (e : ℕ)) → Fin (2 * r + k + 1),
      if StrictMono (fun l => C3.keyS k r (B l)) then ψ B g • (Q B).1 g else 0
    have hS : Loc (⊤ : ℕ∞) S g₀ := by
      apply loc_sum
      intro B _
      by_cases hB : StrictMono (fun l => C3.keyS k r (B l))
      · simp only [if_pos hB]
        exact loc_smulFun _ (hψ B) ((Q B).2 g₀ hg hgG)
      · simp only [if_neg hB]
        exact loc_zero' g₀
    have hT := loc_invsmul (fun g => starRingEnd ℂ (Dmin k r z z' g ⟨j, by omega⟩))
      ((contDiff_starC).comp (contDiff_Dmin z z' _)) ((map_ne_zero _).2 hg) hS
    refine loc_of_eq hT hU₀ hg (fun x hx hxG => ?_)
    show D.vLet k r z z' j hj (false, y) e h.1 x = _
    unfold D.vLet
    rw [if_neg h10, if_neg Bool.false_ne_true]
    congr 1
    unfold C3.AAvop
    apply Finset.sum_congr rfl
    intro B _
    by_cases hB : StrictMono (fun l => C3.keyS k r (B l))
    · rw [if_pos hB, if_pos hB, qminor_agree _ hU₀ _ _ _ h x hx hxG, inv_GV hxG]
    · rw [if_neg hB, if_neg hB]
  · let Q : (Fin (j - (e : ℕ)) → Fin (2 * r + k + 1)) → Wsm (E := E) (Sd z z' j hj) := fun c =>
      (qminor (fun a b => EHt (E := E) (Sd z z' j hj) hU₀ a b) (C3.xR k r (j - (e : ℕ)) hm) c
        ((y : ℂ) + ((2 * r + k : ℕ) : ℂ) / 2)) h
    let ψ : (Fin (j - (e : ℕ)) → Fin (2 * r + k + 1)) → Mat k r → ℂ := fun c g =>
      (Matrix.of fun a l : Fin (j - (e : ℕ)) =>
        herm (Hpk k r) (g *ᵥ bvec (c l)) (bvec (eI k r (Fin.castLE hm a)))).det
    have hψ : ∀ c, ContDiff ℝ ⊤ (ψ c) := by
      intro c
      apply contDiff_det'
      intro a l
      simp only [Matrix.of_apply, herm, mulVec, dotProduct]
      fun_prop
    let S : Mat k r → E := fun g => ∑ c : Fin (j - (e : ℕ)) → Fin (2 * r + k + 1),
      if StrictMono c then ψ c g • (Q c).1 g else 0
    have hS : Loc (⊤ : ℕ∞) S g₀ := by
      apply loc_sum
      intro c _
      by_cases hc : StrictMono c
      · simp only [if_pos hc]
        exact loc_smulFun _ (hψ c) ((Q c).2 g₀ hg hgG)
      · simp only [if_neg hc]
        exact loc_zero' g₀
    have hg' : Dmin k r z z' g₀ ⟨j, by omega⟩ ≠ 0 := hg
    have hT := loc_invsmul (fun g => Dmin k r z z' g ⟨j, by omega⟩) (contDiff_Dmin z z' ⟨j, by omega⟩) hg' hS
    refine loc_of_eq hT hU₀ hg (fun x hx hxG => ?_)
    show D.vLet k r z z' j hj (true, y) e h.1 x = _
    unfold D.vLet
    rw [if_neg h10, if_pos rfl]
    congr 1
    unfold C3.AAop
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : StrictMono c
    · rw [if_pos hc, if_pos hc, qminor_agree _ hU₀ _ _ _ h x hx hxG]
    · rw [if_neg hc, if_neg hc]
end Formalism.FourierDecayAlt.P.PBG
