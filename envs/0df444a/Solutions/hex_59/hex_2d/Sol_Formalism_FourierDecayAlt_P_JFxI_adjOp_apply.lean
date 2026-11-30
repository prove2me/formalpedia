-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JFxI.adjOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:30:54.297158+00:00
-- url     : https://prove2.me/submissions/26b30dc7-f789-4c6b-bcbf-3cf573687028

import Definitions.hex_6a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfExhaustOfAvgCutoff
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Theorems.hex_b1.hex_ad.Thm_Formalism_FourierDecayAlt_P_JFxI_splits_mem
import Theorems.hex_ea.hex_2d.Thm_Formalism_FourierDecayAlt_P_JFxI_rw_leib
import Theorems.hex_0e.hex_37.Thm_Formalism_FourierDecayAlt_P_JFxI_lieOr_eq
import Theorems.hex_42.hex_8f.Thm_Formalism_FourierDecayAlt_P_JFxI_foldr_max_le_iff
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JFxI
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.JFxI
theorem _root_.solution (D : RealPlaceData k r Wp Wq) (Θ : DiffOp k r Wp Wq) (hS : SmoothCoef (Om k r D.z D.z') Θ)
    (f : Mat k r → (Wq →L[ℂ] Wp)) (hf : CkOn (opOrder Θ : ℕ∞) (Om k r D.z D.z') f) (g : Mat k r)
    (hg : g ∈ Om k r D.z D.z') : opApply (adjOp Θ) f g = opAdj Θ f g := by
  have term : ∀ T ∈ Θ, (((splits T.word.reverse).map (adjTerm T)).map
      fun T' : DTerm k r Wp Wq => T'.coef g (Rw T'.word f g)).sum =
        ((-1 : ℂ) ^ T.word.length) • Rw T.word.reverse (fun x => T.coefAdj x (f x)) g := by
    intro T hT
    have hlen : T.word.reverse.length ≤ opOrder Θ := by
      rw [List.length_reverse]
      exact (foldr_max_le_iff (Θ.map fun T => T.word.length) (opOrder Θ)).1 le_rfl T.word.length
        (List.mem_map.2 ⟨T, hT, rfl⟩)
    have hlie : ∀ X ∈ T.word.reverse, inLie k r X := fun X hX => T.word_lie X (List.mem_reverse.1 hX)
    rw [rw_leib D.z D.z' T.coefAdj f (opOrder Θ) (hS T hT).2 hf T.word.reverse hlie hlen g hg, List.smul_sum,
      List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro uv huv
    have hsub : ∀ X ∈ uv.2, inLie k r X := fun X hX => hlie X ((splits_mem _ uv huv).2.1 X hX)
    simp only [Function.comp_apply, adjTerm, lieOr_eq hsub, ContinuousLinearMap.smul_apply]
  have gen : ∀ L : DiffOp k r Wp Wq, (∀ T ∈ L, T ∈ Θ) →
      ((L.flatMap fun T => (splits T.word.reverse).map (adjTerm T)).map
        fun T' : DTerm k r Wp Wq => T'.coef g (Rw T'.word f g)).sum =
      (L.map fun T => ((-1 : ℂ) ^ T.word.length) • Rw T.word.reverse (fun x => T.coefAdj x (f x)) g).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons T L ih =>
      intro hL
      simp only [List.flatMap_cons, List.map_append, List.sum_append]
      rw [term T (hL T (by simp)), ih (fun T' h' => hL T' (by simp [h']))]
      simp
  unfold opApply opAdj adjOp
  exact gen Θ (fun T h => h)
end Formalism.FourierDecayAlt.P.JFxI
