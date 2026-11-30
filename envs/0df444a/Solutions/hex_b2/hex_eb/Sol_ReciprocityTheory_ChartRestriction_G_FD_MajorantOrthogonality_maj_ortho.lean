-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality.maj_ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:41:50.141067+00:00
-- url     : https://prove2.me/submissions/20a770df-bcb8-41d0-bb68-be2f673394dd

import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_47.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermCOrthonormalCoordinates
import Definitions.hex_92.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PositiveSpanMatrices
import Definitions.hex_5b.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCombinations
import Definitions.hex_87.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianPairingAlgebra
import Definitions.hex_86.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMatMulVec
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Theorems.hex_7a.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_mem_dom_iff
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
import Theorems.hex_b9.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicCombinations_hC_comb2_ortho
import Theorems.hex_37.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_ortho_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
namespace ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private lemma sum_inv_mulVec_smul_col_of_det_ne_zero (M : Matrix (Fin r) (Fin r) ℂ) (hM : M.det ≠ 0) (w : Fin r → ℂ) :
    ∑ k, (M⁻¹ *ᵥ w) k • col M k = w := by
  have h2 : M *ᵥ (M⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]
  conv_rhs => rw [← h2]
  funext i
  simp [Matrix.mulVec, dotProduct, col, Finset.sum_apply, mul_comm]
private lemma hermC_col_mat_of_isOrtho (X : Data E r) {x : Frame X.Ψ r} (ho : X.IsOrtho x) (τ : X.Ψ) (k l : Fin r) :
    hermC τ.1 X.Gm (col (mat x τ) k) (col (mat x τ) l) =
      if k = l then (if (k : ℕ) < X.p0 then (1 : ℂ) else -1) else 0 := by
  rw [ReciprocityTheory.ChartRestriction.G.FD.PositiveSpanMatrices.ortho_apply (X := X) ho τ k l]
  by_cases hkl : k = l
  · subst hkl
    by_cases hk : (k : ℕ) < X.p0
    · simp [hk, sgn]
    · simp [hk, sgn]
  · simp [hkl]
end
end ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
theorem _root_.solution (X : Data E r) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (ho : X.IsOrtho x) (τ : X.Ψ)
    (v : Fin r → ℂ) : X.maj x τ v = ReciprocityTheory.MultiplicativeHeights.normSq ((mat x τ)⁻¹ *ᵥ v) := by
  classical
  have hdet : (mat x τ).det ≠ 0 := ((Data.mem_dom_iff X x).mp hx τ).1
  have hf := hermC_col_mat_of_isOrtho X ho τ
  set c := (mat x τ)⁻¹ *ᵥ v with hc
  have hv : v = ∑ k, c k • col (mat x τ) k := (sum_inv_mulVec_smul_col_of_det_ne_zero (mat x τ) hdet v).symm
  have hcol : ∀ a, col (mat x τ) a = ∑ l, (Pi.single a 1 : Fin r → ℂ) l • col (mat x τ) l := by
    intro a
    simp [Pi.single_apply]
  have hpair : ∀ a : Fin r, hermC τ.1 X.Gm v (col (mat x τ) a) = ReciprocityTheory.MultiplicativeHeights.sgn X.p0 a * c a := by
    intro a
    rw [hv, hcol a, ReciprocityTheory.ChartRestriction.G.FD.IsotropicCombinations.hC_comb2_ortho τ.1 X.Gm _ hf]
    simp [ReciprocityTheory.MultiplicativeHeights.jForm, Pi.single_apply, apply_ite]
  have hgp : X.gramPos x τ = 1 := by
    unfold Data.gramPos
    rw [ho τ]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.diagonal_apply, sgn, a.isLt]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hab, Fin.castLE_inj]
  have hpos : X.posPart x τ v = ∑ a : Fin X.p0, ‖c (Fin.castLE X.p0_le a)‖ ^ 2 := by
    unfold Data.posPart
    rw [hgp, inv_one]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hpair]
    simp [ReciprocityTheory.MultiplicativeHeights.sgn]
  have hself : (hermC τ.1 X.Gm v v).re = ∑ k : Fin r, (if (k : ℕ) < X.p0 then (1 : ℝ) else -1) * ‖c k‖ ^ 2 := by
    rw [hv, ReciprocityTheory.ChartRestriction.G.FD.IsotropicCombinations.hC_comb2_ortho τ.1 X.Gm _ hf]
    simp only [ReciprocityTheory.MultiplicativeHeights.jForm, Complex.re_sum, ReciprocityTheory.MultiplicativeHeights.sgn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.conj_mul']
    have hre : (((‖c k‖ : ℝ) : ℂ) ^ 2).re = ‖c k‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    split_ifs <;> simp [hre]
  unfold Data.maj
  rw [hpos, hself]
  unfold ReciprocityTheory.MultiplicativeHeights.normSq
  have hsplit : ∑ a : Fin X.p0, ‖c (Fin.castLE X.p0_le a)‖ ^ 2 =
      ∑ k : Fin r, if (k : ℕ) < X.p0 then ‖c k‖ ^ 2 else 0 :=
    Fintype.sum_of_injective (Fin.castLE X.p0_le) (Fin.castLE_injective _) _ _
      (fun k hk => by
        rw [if_neg]
        intro hlt
        exact hk ⟨⟨k, hlt⟩, Fin.ext rfl⟩)
      (fun a => by simp [a.isLt])
  rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring
end ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
