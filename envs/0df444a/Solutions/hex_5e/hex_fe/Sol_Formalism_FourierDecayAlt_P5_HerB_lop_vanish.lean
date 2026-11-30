-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.lop_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:44:29.018261+00:00
-- url     : https://prove2.me/submissions/5c23df8b-8906-4554-b2f8-1249c859252b

import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_27.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePairOfSquareIntegrable
import Theorems.hex_62.hex_0c.Thm_Formalism_FourierDecayAlt_P5_HerA_smoothLev_slice
import Theorems.hex_fb.hex_55.Thm_Formalism_FourierDecayAlt_P5_radSp_zero_off
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0f.hex_6a.Thm_Formalism_FourierDecayAlt_P_transfer_linear_local
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (X : ActualOps k r z z' π π') (l : Lt) (Φ : RadSp k r z z' π π') (c : Fin r → ℂ)
    (hc : c ∈ OmX r) (ε : ℝ)
    (h0 : ∀ g ∈ Glev k r (Fin.last r), GGl k r z z' g < ε → (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0) :
    ∀ g ∈ Glev k r (Fin.last r), GGl k r z z' g < ε → (lop X l Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0 := by
  intro g hg hG
  by_cases hd : (c, g) ∈ DomR k r z z'
  · rcases l with ⟨a, b, Y⟩ | j
    · show (X.t Y a b Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0
      have e := X.t_apply Y a b Φ (c, g) hd
      simp only at e
      rw [e]
      set D : Set (Mx k r) := {g | 0 < GGl k r z z' g ∧ GGl k r z z' g < ε} with hDdef
      have hDo : IsOpen D := (isOpen_lt continuous_const (P.Qx5.GGl_continuous k r z z')).inter
        (isOpen_lt (P.Qx5.GGl_continuous k r z z') continuous_const)
      have hDG : D ⊆ {g | 0 < GGl k r z z' g} := fun g hg => hg.1
      have hgD : g ∈ Glev k r (Fin.last r) ∩ D := ⟨hg, hd.2.2, hG⟩
      have hS1 := smoothLev_slice Φ c hc D hDG
      have hS0 : SmoothLev k r (Fin.last r) D (fun _ : Mx k r => (0 : Wq →L[ℂ] Wp)) := by
        intro g₀ _
        exact ⟨Set.univ, fun _ => 0, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
      have hL := Formalism.FourierDecayAlt.P.transfer_linear_local (Wq →L[ℂ] Wp) k r z z' (Fin.last r) D Y a b
        (fun g => (Φ : Fn k r (Wq →L[ℂ] Wp)) c g) (fun _ => 0) 1 hDo hS1 hS0 g hgD
      have hL0 := Formalism.FourierDecayAlt.P.transfer_linear_local (Wq →L[ℂ] Wp) k r z z' (Fin.last r) D Y a b
        (fun _ => (0 : Wq →L[ℂ] Wp)) (fun _ => 0) 1 hDo hS0 hS0 g hgD
      have h00 : tL k r z z' (Fin.last r) Y a b (fun _ : Mx k r => (0 : Wq →L[ℂ] Wp)) g = 0 := by
        have h := hL0.1
        simp only [smul_zero, add_zero, one_smul] at h
        have h2 : tL k r z z' (Fin.last r) Y a b (fun _ : Mx k r => (0 : Wq →L[ℂ] Wp)) g +
            tL k r z z' (Fin.last r) Y a b (fun _ : Mx k r => (0 : Wq →L[ℂ] Wp)) g =
            tL k r z z' (Fin.last r) Y a b (fun _ : Mx k r => (0 : Wq →L[ℂ] Wp)) g + 0 := by
          rw [add_zero]; exact h.symm
        exact add_left_cancel h2
      have hloc := hL.2 (fun x hx => h0 x hx.1 hx.2.2)
      rw [show (Φ : Fn k r (Wq →L[ℂ] Wp)) c = fun g => (Φ : Fn k r (Wq →L[ℂ] Wp)) c g from rfl, hloc, h00]
    · show (X.fn j Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0
      have e := X.fn_apply j Φ (c, g) hd
      simp only at e
      rw [e, h0 g hg hG, smul_zero]
  · exact radSp_zero_off (lop X l Φ) (x := (c, g)) hd
end Formalism.FourierDecayAlt.P5.HerB
