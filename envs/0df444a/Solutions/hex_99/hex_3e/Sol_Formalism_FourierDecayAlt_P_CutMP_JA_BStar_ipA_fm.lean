-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.ipA_fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:47:40.012001+00:00
-- url     : https://prove2.me/submissions/0e87541d-00b7-45e5-be71-78a8fd165e97

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_b4.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_cjD
import Theorems.hex_66.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_star_fnP
import Theorems.hex_f0.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cont
import Theorems.hex_43.hex_9d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evQ_cont
import Theorems.hex_1e.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_actA_fm_apply
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution {b : A P (DQ P)} (hb : FM P b) {ε : ℝ} (U V : M.Ty P → SmQ P.r P.TT)
    (hU0 : ∀ π q, Gq P q < ε → evQ P (U π) q = 0)
    (hU : ∀ π, IntegrableOn (fun q => ‖evQ P (U π) q‖ ^ 2) {q | ε ≤ Gq P q} (mu0 P.r P.TT))
    (hV : ∀ π, IntegrableOn (fun q => ‖evQ P (V π) q‖ ^ 2) {q | ε ≤ Gq P q} (mu0 P.r P.TT)) :
    ipA P U (actA P b V) = ipA P (actA P (star b) U) V := by
  choose β C hβ hC using hb
  have hS : ∀ π π', star b π π' = (DQ P).fnP (cjD P (β π' π)) (cjD P (cjD P (β π' π))) := fun π π' => by
    rw [Matrix.star_apply, hβ, star_fnP, cjD_cjD]
  have hCc : ∀ π π' q, ‖evD P q (cjD P (β π π'))‖ ≤ C π π' := fun π π' q => by
    rw [evD_cjD, Complex.norm_conj]; exact hC π π' q
  have hint : ∀ (π π' : M.Ty P) (γ : (DQ P).R) (Cγ : ℝ), (∀ q, ‖evD P q γ‖ ≤ Cγ) →
      Integrable (fun q => evQ P (U π) q * (evD P q γ * conj (evQ P (V π') q))) (mu0 P.r P.TT) := by
    intro π π' γ Cγ hγ
    have hsupp : Function.support (fun q => evQ P (U π) q * (evD P q γ * conj (evQ P (V π') q))) ⊆
        {q | ε ≤ Gq P q} := by
      intro q hq
      by_contra h
      simp only [Set.mem_ofPred_eq, not_le] at h
      exact hq (by simp only [hU0 π q h, zero_mul])
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    refine Integrable.mono' (((hU π).add (hV π')).const_mul (max Cγ 0)) ?_ ?_
    · exact ((evQ_cont P (U π)).mul ((evD_cont P γ).mul
        (Complex.continuous_conj.comp (evQ_cont P (V π'))))).aestronglyMeasurable
    · filter_upwards with q
      simp only [Pi.add_apply]
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have h1 : ‖evD P q γ‖ ≤ max Cγ 0 := (hγ q).trans (le_max_left _ _)
      have h2 : 0 ≤ max Cγ 0 := le_max_right _ _
      have ha := norm_nonneg (evQ P (U π) q)
      have hc := norm_nonneg (evQ P (V π') q)
      have hg := norm_nonneg (evD P q γ)
      have h3 : ‖evQ P (U π) q‖ * ‖evQ P (V π') q‖ ≤ ‖evQ P (U π) q‖ ^ 2 + ‖evQ P (V π') q‖ ^ 2 := by
        nlinarith [sq_nonneg (‖evQ P (U π) q‖ - ‖evQ P (V π') q‖)]
      calc ‖evQ P (U π) q‖ * (‖evD P q γ‖ * ‖evQ P (V π') q‖)
          = ‖evD P q γ‖ * (‖evQ P (U π) q‖ * ‖evQ P (V π') q‖) := by ring
        _ ≤ max Cγ 0 * (‖evQ P (U π) q‖ ^ 2 + ‖evQ P (V π') q‖ ^ 2) :=
          mul_le_mul h1 h3 (mul_nonneg ha hc) h2
  have eL : ∀ π, ∫ q, evQ P (U π) q * conj (evQ P (actA P b V π) q) ∂mu0 P.r P.TT =
      ∑ π', ∫ q, evQ P (U π) q * (evD P q (cjD P (β π π')) * conj (evQ P (V π') q)) ∂mu0 P.r P.TT := by
    intro π
    rw [← integral_finsetSum _ (fun π' _ => hint π π' _ _ (hCc π π'))]
    congr 1; funext q
    rw [actA_fm_apply P hβ V π q, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π' _ => ?_
    rw [map_mul, evD_cjD]
  have eR : ∀ π, ∫ q, evQ P (actA P (star b) U π) q * conj (evQ P (V π) q) ∂mu0 P.r P.TT =
      ∑ π', ∫ q, evQ P (U π') q * (evD P q (cjD P (β π' π)) * conj (evQ P (V π) q)) ∂mu0 P.r P.TT := by
    intro π
    rw [← integral_finsetSum _ (fun π' _ => hint π' π _ _ (hCc π' π))]
    congr 1; funext q
    rw [actA_fm_apply P hS U π q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π' _ => ?_
    ring
  show ∑ π, ∫ q, evQ P (U π) q * conj (evQ P (actA P b V π) q) ∂mu0 P.r P.TT =
    ∑ π, ∫ q, evQ P (actA P (star b) U π) q * conj (evQ P (V π) q) ∂mu0 P.r P.TT
  rw [Finset.sum_congr rfl fun π _ => eL π, Finset.sum_congr rfl fun π _ => eR π, Finset.sum_comm]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
