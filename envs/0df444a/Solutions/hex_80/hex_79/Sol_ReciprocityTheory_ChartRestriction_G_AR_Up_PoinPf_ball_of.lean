-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.ball_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:42.922323+00:00
-- url     : https://prove2.me/submissions/6145da13-2351-4048-b83f-a3b0a52137a0

import Definitions.hex_80.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfB
import Definitions.hex_66.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfC
import Theorems.hex_1c.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_sq_pow_half
import Theorems.hex_88.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_key_int
import Theorems.hex_74.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_supR_mono
import Theorems.hex_97.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Bset_mono
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem apply_cc_eq_starRingEnd_apply (τ : E →+* ℂ) (z : E) : τ (cc z) = starRingEnd ℂ (τ z) := by
  unfold cc
  first
    | exact NumberField.IsCMField.complexEmbedding_complexConj τ z
    | exact NumberField.IsCMField.complexEmbedding_complexConj E τ z
    | exact NumberField.IsCMField.complexEmbedding_complexConj (K := E) τ z
    | simp
private theorem gram_eq_transpose_mul_mul_map_conj (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (M : Matrix (Fin r) (Fin r) ℂ) :
    ReciprocityTheory.ChartRestriction.G.FD.gram τ G M = M.transpose * G.map τ * M.map (starRingEnd ℂ) := by
  ext a b
  simp only [ReciprocityTheory.ChartRestriction.G.FD.gram, ReciprocityTheory.ChartRestriction.G.FD.hermC, ReciprocityTheory.ChartRestriction.G.FD.col, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  all_goals rw [Finset.sum_comm]
private theorem transpose_mul_mul_map_cc_eq_of_isUStab' {γ : GL (Fin r) E} {G : Matrix (Fin r) (Fin r) E}
    {Λ : Submodule (𝓞 E) (Fin r → E)} (h : IsUStab G Λ γ) :
    (γ : Matrix (Fin r) (Fin r) E).transpose * G * (γ : Matrix (Fin r) (Fin r) E).map cc = G := by
  ext p q
  have hcs : ∀ b, cc ((Pi.single q (1 : E) : Fin r → E) b) = (Pi.single q (1 : E) : Fin r → E) b := by
    intro b
    by_cases hb : b = q
    · subst hb
      simp [cc]
    · simp [cc, hb, Pi.single_apply]
  have hv : ∀ (j a : Fin r), ((γ : Matrix (Fin r) (Fin r) E) *ᵥ (Pi.single j (1 : E) : Fin r → E)) a =
      (γ : Matrix (Fin r) (Fin r) E) a j := by
    intro j a
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : ∑ a, ∑ b, (Pi.single p (1 : E) : Fin r → E) a * G a b * (Pi.single q (1 : E) : Fin r → E) b =
      G p q := by
    simp [Pi.single_apply]
  have h1 := h.1 (Pi.single p (1 : E) : Fin r → E) (Pi.single q (1 : E) : Fin r → E)
  simp only [herm, hv, hcs] at h1
  rw [h2] at h1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact h1
private theorem gram_mat_lact (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (x : Frame X.Ψ r)
    (τ : X.Ψ) : ReciprocityTheory.ChartRestriction.G.FD.gram τ.1 X.Gm (mat (lact γ x) τ) = ReciprocityTheory.ChartRestriction.G.FD.gram τ.1 X.Gm (mat x τ) := by
  have hU := transpose_mul_mul_map_cc_eq_of_isUStab' (X.Γ_stab γ hγ)
  have hA : ((γ : Matrix (Fin r) (Fin r) E).map τ.1).map (starRingEnd ℂ) =
      ((γ : Matrix (Fin r) (Fin r) E).map cc).map τ.1 := by
    ext a b
    simp only [Matrix.map_apply]
    exact (apply_cc_eq_starRingEnd_apply τ.1 _).symm
  have hm : mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := rfl
  have hU' : ((γ : Matrix (Fin r) (Fin r) E).map τ.1).transpose * X.Gm.map τ.1 *
      ((γ : Matrix (Fin r) (Fin r) E).map cc).map τ.1 = X.Gm.map τ.1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hU]
  have key : ∀ Y : Matrix (Fin r) (Fin r) ℂ, ((γ : Matrix (Fin r) (Fin r) E).map τ.1).transpose *
      (X.Gm.map τ.1 * (((γ : Matrix (Fin r) (Fin r) E).map cc).map τ.1 * Y)) = X.Gm.map τ.1 * Y := by
    intro Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU']
  rw [gram_eq_transpose_mul_mul_map_conj, gram_eq_transpose_mul_mul_map_conj, hm, Matrix.transpose_mul, Matrix.map_mul, hA]
  simp only [Matrix.mul_assoc]
  rw [key]
private theorem lact_mem_dom_of_mem_Γ (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {x : Frame X.Ψ r}
    (hx : x ∈ X.dom) : lact γ x ∈ X.dom := by
  simp only [Data.dom, GG, Set.mem_setOf_eq] at hx ⊢
  intro τ
  obtain ⟨h1, h2⟩ := hx τ
  refine ⟨?_, fun i => ?_⟩
  · show ((γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ).det ≠ 0
    rw [Matrix.det_mul]
    refine mul_ne_zero ?_ h1
    have hd : ((γ : Matrix (Fin r) (Fin r) E).map τ.1).det = τ.1 (γ : Matrix (Fin r) (Fin r) E).det :=
      (RingHom.map_det τ.1 _).symm
    rw [hd]
    exact (map_ne_zero τ.1).mpr ((Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit).ne_zero
  · have hd : dmin X.Gm (lact γ x) τ i = dmin X.Gm x τ i := by
      unfold dmin
      rw [gram_mat_lact X hγ x τ]
    rw [hd]
    exact h2 i
private theorem differentiable_lact_upper_bounds (X : Data E r) (γ : GL (Fin r) E) :
    Differentiable ℂ (fun y : Frame X.Ψ r => lact γ y) := by
  refine differentiable_pi.mpr fun τ => differentiable_pi.mpr fun a =>
    differentiable_pi.mpr fun b => ?_
  simp only [lact, mat, Matrix.mul_apply, Matrix.of_apply]
  first
    | fun_prop
    | exact Differentiable.sum fun k _ => ((differentiable_apply b).comp
        ((differentiable_apply k).comp (differentiable_apply τ))).const_mul _
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution (hA : SubMeanStatement (E := E)) (hS : SumBallStatement (E := E)) :
    BallStatement (E := E) := by
  intro r X x0 la W bb F P hH ρ hρ hρ1
  have hH' := hH
  unfold Hyp at hH'
  obtain ⟨_, _, hMW, hWL, _, _, _, hBE, _⟩ := hH'
  unfold WLower at hWL
  obtain ⟨c, hc, hcW⟩ := hWL
  have hBE2 := hBE
  unfold IsBEq at hBE2
  have hPd : DifferentiableOn ℂ P X.dom := hBE2.1
  obtain ⟨ρ0, hρ0, hρ01, CS, hCS, hsum⟩ := hS r X x0 la W bb F P hH
  obtain ⟨ρ', hρ'd⟩ : ∃ ρ' : ℝ, ρ' = min ρ ρ0 := ⟨_, rfl⟩
  have hρ'ρ : ρ' ≤ ρ := hρ'd ▸ min_le_left _ _
  have hρ'ρ0 : ρ' ≤ ρ0 := hρ'd ▸ min_le_right _ _
  have hρ'0 : 0 < ρ' := hρ'd ▸ lt_min hρ hρ0
  have hρ'1 : ρ' ≤ 1 := hρ'ρ.trans hρ1
  obtain ⟨CA, hCA, hsub⟩ := hA r X la ρ' hρ'0 hρ'1
  refine ⟨(CA ^ (1 / 2 : ℝ) * CS).toReal, fun x hx hxo => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hCA.ne) hCS.ne)]
  have hpt : ∀ γ : X.Γ, ‖P (lact γ.1 x)‖ₑ ≤ CA ^ (1 / 2 : ℝ) * supR X la W ρ x *
      (∫⁻ w in Bset X x ρ0, ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))) ^ (1 / 2 : ℝ) := by
    intro γ
    have hdγ : DifferentiableOn ℂ (fun y => P (lact γ.1 y)) X.dom :=
      hPd.comp (differentiable_lact_upper_bounds X γ.1).differentiableOn (fun y hy => lact_mem_dom_of_mem_Γ X γ.2 hy)
    have h1 : ‖P (lact γ.1 x)‖ₑ ^ 2 ≤ CA * ∫⁻ w in Bset X x ρ', ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-phla X la (cpt X x w))) :=
      hsub (fun y => P (lact γ.1 y)) hdγ x hx hxo
    have hfin0 : ∫⁻ w in Bset X x ρ0, ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w)) ≠ ⊤ := by
      have ht : (∫⁻ w in Bset X x ρ0, ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ne_top_of_le_ne_top hCS.ne ((ENNReal.le_tsum γ).trans (hsum x hx hxo))
      intro hT
      apply ht
      rw [hT]
      exact ENNReal.top_rpow_of_pos (by norm_num)
    have hmonoI : ∫⁻ w in Bset X x ρ', ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w)) ≤ ∫⁻ w in Bset X x ρ0, ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w)) := lintegral_mono_set (Bset_mono X x hρ'ρ0)
    have hfin' : ∫⁻ w in Bset X x ρ', ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w)) ≠ ⊤ := ne_top_of_le_ne_top hfin0 hmonoI
    have h2 := key_int X la W hMW hc hcW P hPd γ.2 hfin'
    have hsm : supR X la W ρ' x ≤ supR X la W ρ x := supR_mono X la W hρ'ρ x
    set I0 := ∫⁻ w in Bset X x ρ0, ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))
    set I1 := ∫⁻ w in Bset X x ρ', ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))
    have h3 : ‖P (lact γ.1 x)‖ₑ ^ 2 ≤ CA * (supR X la W ρ x ^ 2 * I0) := by
      refine h1.trans ?_
      calc CA * ∫⁻ w in Bset X x ρ', ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-phla X la (cpt X x w)))
          ≤ CA * (supR X la W ρ' x ^ 2 * I1) := by gcongr
        _ ≤ CA * (supR X la W ρ x ^ 2 * I0) := by gcongr
    calc ‖P (lact γ.1 x)‖ₑ = (‖P (lact γ.1 x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := (sq_pow_half _).symm
      _ ≤ (CA * (supR X la W ρ x ^ 2 * I0)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h3 (by norm_num)
      _ = CA ^ (1 / 2 : ℝ) * supR X la W ρ x * I0 ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          sq_pow_half, mul_assoc]
  calc ∑' γ : X.Γ, ‖P (lact γ.1 x)‖ₑ
      ≤ ∑' γ : X.Γ, CA ^ (1 / 2 : ℝ) * supR X la W ρ x * (∫⁻ w in Bset X x ρ0, ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))) ^ (1 / 2 : ℝ) := by
        first
          | exact ENNReal.tsum_le_tsum hpt
          | exact ENNReal.tsum_mono hpt
          | exact tsum_mono ENNReal.summable ENNReal.summable hpt
    _ = CA ^ (1 / 2 : ℝ) * supR X la W ρ x * ∑' γ : X.Γ, (∫⁻ w in Bset X x ρ0, ‖P (lact γ.1 (cpt X x w))‖ₑ ^ 2 * W (lact γ.1 (cpt X x w))) ^ (1 / 2 : ℝ) :=
        ENNReal.tsum_mul_left
    _ ≤ CA ^ (1 / 2 : ℝ) * supR X la W ρ x * CS := by
        gcongr
        exact hsum x hx hxo
    _ = CA ^ (1 / 2 : ℝ) * CS * supR X la W ρ x := by ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
