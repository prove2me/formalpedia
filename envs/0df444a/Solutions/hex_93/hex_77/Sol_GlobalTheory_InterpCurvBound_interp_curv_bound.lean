-- Prove2me | solution 1 for GlobalTheory.InterpCurvBound.interp_curv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:09.061991+00:00
-- url     : https://prove2.me/submissions/39c3c7f2-bf2b-4c7b-b1fb-129d42323bcd

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormulaStatement
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifferenceStatement
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitianStatement
import Definitions.hex_ea.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormulaStatement
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomyStatement
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationPositiveFrameStatement
import Definitions.hex_d0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBound
import Theorems.hex_e7.hex_0d.Thm_GlobalTheory_InterpCurvBound_fin_ineq
import Theorems.hex_cb.hex_e3.Thm_GlobalTheory_HermFrame_IsHermFrame_eventually_herm
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_HermFrame_IsHermFrame_two
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_f3.hex_96.Thm_GlobalTheory_HermFrame_form_add
import Theorems.hex_df.hex_c0.Thm_GlobalTheory_HermFrame_form_curv
import Theorems.hex_63.hex_66.Thm_GlobalTheory_HermFrame_form_smul
import Theorems.hex_c8.hex_e0.Thm_GlobalTheory_HermFrame_gnorm_sq
import Theorems.hex_1e.hex_4f.Thm_GlobalTheory_HermFrame_norm_form_le
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_dd.hex_5a.Thm_GlobalTheory_HermFrame_twoFormBound_curv_two_mul
import Theorems.hex_0a.hex_b6.Thm_GlobalTheory_T_chern_curvature_hermitian_formula
import Theorems.hex_9d.hex_21.Thm_GlobalTheory_T_ddbar_form_interpolated_hermitian
import Theorems.hex_4d.hex_77.Thm_GlobalTheory_T_interpolated_connection_difference
import Theorems.hex_77.hex_8a.Thm_GlobalTheory_T_interpolated_form_constant_formula
import Theorems.hex_17.hex_fd.Thm_GlobalTheory_T_interpolated_form_dichotomy
import Theorems.hex_92.hex_87.Thm_GlobalTheory_T_interpolation_positive_frame
import Theorems.hex_d6.hex_8a.Thm_GlobalTheory_im_leviForm_apply_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurvBound
namespace GlobalTheory.InterpCurvBound
theorem _root_.solution : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {Cμ C₀ C₂ C₃ K : ℝ} {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r s : (ι → ℂ) → ℝ} {G : (ι → ℂ) → Matrix ι ι ℂ}, IsPosFrame U H₀ → IsPosFrame U H → (∀ z ∈ U, 1 < r z) → ContDiffOn ℝ ∞ s U → (∀ z ∈ U, (G z).PosSemidef) → PowComparable U r Cμ H₀ H → OneFormBound U H₀ G (fun z ξ => conn H z ξ - conn H₀ z ξ) C₂ → TwoFormBound U H G (curv H) C₃ → TwoFormBound U H₀ G (curv H₀) C₀ → (0 ≤ Cμ → WeightBound K Cμ U r s G) → TwoFormBound U (interp H₀ H s) G (curv (interp H₀ H s)) (2 * (|C₀| + |C₃| + 2 * C₂ ^ 2 + 4 * |K| + 3 * K ^ 2)) := by
  intro ι n _ _ _ Cμ C₀ C₂ C₃ K U H₀ H r s G h₀ h hr hs hG hPC hA hF hF₀ hW
  have hC'0 : 0 ≤ |C₀| + |C₃| + 2 * C₂ ^ 2 + 4 * |K| + 3 * K ^ 2 := by positivity
  rcases isEmpty_or_nonempty n with hn | hn
  · intro z hz
    refine ⟨?_, hG z hz, fun ξ η => ?_⟩
    · exact ⟨by ext i; exact isEmptyElim i, fun x hx => (hx (Subsingleton.elim _ _)).elim⟩
    · have h1 := gnorm_nonneg (G z) ξ
      have h2 := gnorm_nonneg (G z) η
      refine opNorm_le_of_bound (by positivity) fun v => ?_
      rw [Subsingleton.elim v 0]; simp
  obtain ⟨i⟩ := hn
  have hCμ : ∀ z ∈ U, 0 ≤ Cμ := by
    intro z hz
    have hv : (Pi.single i 1 : n → ℂ) ≠ 0 := by
      intro h0; have := congrFun h0 i; simp at this
    have ha := (posDef_iff.1 (h₀.posDef z hz)).2 _ hv
    have ha' : 0 < (form (H₀ z) (Pi.single i 1) (Pi.single i 1)).re := (Complex.lt_def.1 ha).1
    obtain ⟨h1, h2⟩ := hPC z hz (Pi.single i 1)
    have h3 : r z ^ (-Cμ) ≤ r z ^ Cμ := le_of_mul_le_mul_right (h1.trans h2) ha'
    have := (Real.rpow_le_rpow_left_iff (hr z hz)).1 h3
    linarith
  have hWz := fun z (hz : z ∈ U) => hW (hCμ z hz) z hz
  have hPs : IsPosFrame U (interp H₀ H s) :=
    GlobalTheory.T.interpolation_positive_frame h₀ h hs fun z hz => ⟨(hWz z hz).1, (hWz z hz).2.1⟩
  refine twoFormBound_curv_two_mul hPs hG hC'0 fun z hz ξ v => ?_
  obtain ⟨hs0, hs1, hWξ⟩ := hWz z hz
  have hf₀ := h₀.isHermFrame
  have hf := h.isHermFrame
  have hfs := hPs.isHermFrame
  have hsC : ContDiffAt ℝ 2 s z := (hs.contDiffAt (h₀.isOpen.mem_nhds hz)).of_le (by norm_cast)
  have e₀ := GlobalTheory.T.chern_curvature_hermitian_formula (hf₀.two hz) (hf₀.eventually_herm hz) (hf₀.isUnit z hz) ξ v
  have e₁ := GlobalTheory.T.chern_curvature_hermitian_formula (hf.two hz) (hf.eventually_herm hz) (hf.isUnit z hz) ξ v
  have es := GlobalTheory.T.chern_curvature_hermitian_formula (hfs.two hz) (hfs.eventually_herm hz) (hfs.isUnit z hz) ξ v
  have eX := GlobalTheory.T.interpolated_connection_difference (hf₀.one hz) (hf.one hz) (hsC.differentiableAt two_ne_zero) (hf₀.isUnit z hz)
    (hf.isUnit z hz) (hfs.isUnit z hz) ξ v
  have eD := GlobalTheory.T.ddbar_form_interpolated_hermitian (hf₀.two hz) (hf.two hz) hsC (hf₀.eventually_herm hz) (hf.eventually_herm hz)
    (hf₀.isUnit z hz) (hf.isUnit z hz) ξ v
  have eI := GlobalTheory.T.interpolated_form_constant_formula (s z) (h₀.posDef z hz).isHermitian (h.posDef z hz).isHermitian e₀ e₁ es eD eX
  have hreal : starRingEnd ℂ (form (interp H₀ H s z) (curv (interp H₀ H s) z ξ ξ *ᵥ v) v) =
      form (interp H₀ H s z) (curv (interp H₀ H s) z ξ ξ *ᵥ v) v := by
    rw [conj_form (hPs.posDef z hz).isHermitian,
      form_curv (hfs.two hz) (hfs.eventually_herm hz) (hfs.isUnit z hz)]
  have hnorm := (Complex.abs_re_eq_norm.2 (Complex.conj_eq_iff_im.1 hreal)).symm
  have hρ : 0 < r z ^ (-Cμ) := Real.rpow_pos_of_pos (by linarith [hr z hz]) _
  have hρb : r z ^ (-Cμ) * (form (H z) v v).re ≤ (form (H₀ z) v v).re := by
    have h2 := (hPC z hz v).2
    have h3 : r z ^ (-Cμ) * r z ^ Cμ = 1 := by
      rw [Real.rpow_neg (by linarith [hr z hz]), inv_mul_cancel₀ (Real.rpow_pos_of_pos (by linarith [hr z hz]) _).ne']
    calc r z ^ (-Cμ) * (form (H z) v v).re ≤ r z ^ (-Cμ) * (r z ^ Cμ * (form (H₀ z) v v).re) :=
          mul_le_mul_of_nonneg_left h2 hρ.le
      _ = (form (H₀ z) v v).re := by rw [← mul_assoc, h3, one_mul]
  have hY : gnorm (H₀ z) ((conn H z ξ - conn H₀ z ξ) *ᵥ v) ≤ C₂ * gnorm (G z) ξ * gnorm (H₀ z) v :=
    (gnorm_mulVec_le (h₀.posDef z hz) (h₀.posDef z hz).posSemidef _ v).trans
      (mul_le_mul_of_nonneg_right ((hA z hz).2.2 ξ) (gnorm_nonneg _ _))
  have hB := GlobalTheory.T.interpolated_form_dichotomy (h₀.posDef z hz) (h.posDef z hz) hs0 hs1 hρ (gnorm_nonneg (G z) ξ)
    (im_leviForm_apply_self hsC ξ) (hPC z hz v).1 hρb hY eX (hWξ ξ)
  have hΦ₀ := hF₀.norm_form_le hz ξ v
  have hΦ := hF.norm_form_le hz ξ v
  rw [gnorm_sq (h₀.posDef z hz).posSemidef] at hΦ₀
  rw [gnorm_sq (h.posDef z hz).posSemidef] at hΦ
  have hV : gnorm (interp H₀ H s z) v ^ 2 = (1 - s z) * (form (H₀ z) v v).re + s z * (form (H z) v v).re := by
    rw [gnorm_sq (hPs.posDef z hz).posSemidef]
    show (form (((1 - s z : ℝ) : ℂ) • H₀ z + (s z : ℂ) • H z) v v).re = _
    rw [form_add, form_smul, form_smul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have ha : 0 ≤ (form (H₀ z) v v).re := by rw [← gnorm_sq (h₀.posDef z hz).posSemidef]; positivity
  have hb : 0 ≤ (form (H z) v v).re := by rw [← gnorm_sq (h.posDef z hz).posSemidef]; positivity
  rw [hnorm, eI, hV]
  refine (fin_ineq hs0 hs1 ha hb (sq_nonneg (gnorm (G z) ξ)) hΦ₀ hΦ hB).trans_eq (by ring)
end GlobalTheory.InterpCurvBound
