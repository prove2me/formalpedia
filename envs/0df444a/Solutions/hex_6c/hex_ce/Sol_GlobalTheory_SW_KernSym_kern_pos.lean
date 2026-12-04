-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.kern_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:06.258826+00:00
-- url     : https://prove2.me/submissions/f3b88f17-105b-4a07-b426-89cb3318cdf7

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_2f.hex_cf.Thm_GlobalTheory_SW_KernSym_gram_eq_mul
import Theorems.hex_46.hex_75.Thm_GlobalTheory_SW_KernSym_sgnM_mul_self
import Theorems.hex_7d.hex_c8.Thm_GlobalTheory_SW_KernSym_kZero_ortho
import Theorems.hex_85.hex_a0.Thm_GlobalTheory_SW_KernSym_letterCoord_letterDir
import Theorems.hex_94.hex_25.Thm_GlobalTheory_SW_KernSym_apolar_norm_pos
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_SW_KernSym_polyDeriv_barP_exp
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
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



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
variable {X}
namespace GlobalTheory.SW.KernSym
theorem _root_.solution {m : ℕ} (P : Fin m → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) (hP : ∃ j, P j ≠ 0)
    {x : Frame X.Ψ r} (hx : ∀ τ : X.Ψ, gram τ.1 X.Gm (mat x τ) = sgnM X) :
    0 < (kern X hr idx P x x).re := by
  set t : Harm.Var X.Ψ q0 X.p0 (Fin n) → ℝ := fun l => π * -(l.1.1 X.κ0).im with ht
  have tpos (l) : 0 < t l := mul_pos Real.pi_pos (neg_pos.2 (X.κ0_sign l.1))
  have hC : 0 < ∏ τ : X.Ψ, normSq (mat x τ).det ^ (n / 2) := by
    refine Finset.prod_pos fun τ _ => pow_pos (normSq_pos.2 fun h0 => ?_) _
    have hd := congrArg det (hx τ)
    have hd' := congrArg det (sgnM_mul_self X)
    rw [gram_eq_mul, det_mul, det_mul, det_transpose, h0, zero_mul, zero_mul] at hd
    rw [det_mul, det_one, ← hd, zero_mul] at hd'
    exact zero_ne_one hd'
  have h (z : Fin n → Fin g → ℂ) : kZero X idx x x z = fun w =>
      ((∏ τ : X.Ψ, normSq (mat x τ).det ^ (n / 2) : ℝ) : ℂ) *
        cexp (∑ l, t l * letterCoord X hr idx l z * letterCoord X hr idx l w) := by
    funext w
    rw [kZero_ortho idx hx, Fintype.sum_prod_type]
    congr 2
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_prod_type, ← (rowIdx hr).sum_comp]
    rfl
  simp only [kern, biDeriv, h, polyDeriv_barP_exp _ _ _ (letterCoord_letterDir X hr idx), re_sum,
    ofReal_re]
  obtain ⟨j, hj⟩ := hP
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, mul_pos hC (apolar_norm_pos hj tpos)⟩
  by_cases hi : P i = 0
  · simp [hi]
  · exact (mul_pos hC (apolar_norm_pos hi tpos)).le
end GlobalTheory.SW.KernSym
