-- Prove2me | solution 1 for GlobalTheory.SW.DblVac.eq_of_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:32:16.725151+00:00
-- url     : https://prove2.me/submissions/07a30ab0-f645-4e40-b372-1732bee64da1

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Theorems.hex_34.hex_16.Thm_GlobalTheory_SW_DblVac_mem_sup_of_dual_inf
import Theorems.hex_21.hex_b6.Thm_GlobalTheory_SW_DblVac_EF_eq_trace
import Theorems.hex_3c.hex_93.Thm_GlobalTheory_SW_DblVac_EF_eq_of_graph
import Theorems.hex_ce.hex_69.Thm_GlobalTheory_SW_DblVac_tens_mono
import Theorems.hex_79.hex_5c.Thm_GlobalTheory_SW_DblVac_exists_lift
import Theorems.hex_e1.hex_13.Thm_GlobalTheory_SW_DblVac_rowForm_apply
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_SW_HAct_skew
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_SW_TensLat_EF_swap
import Theorems.hex_06.hex_d1.Thm_GlobalTheory_SW_TensVac_epsW_mul_conj
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_15.hex_2c.Thm_GlobalTheory_SW_Vac_exists_lift
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblVac
open DiagSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} {X : Data E r}
namespace GlobalTheory.SW.DblVac
theorem _root_.solution (w : E) {L₁ L₂ : Lt E r} {β : Matrix (Fin r) (Fin r) E} (hc : ccT β = β)
    (hβ : ∀ d ∈ L₁ ⊔ L₂, ∃ y₁ ∈ L₁, ∃ y₂ ∈ L₂, Sum.elim y₁ y₂ ᵥ* dblT X = Sum.elim d (d ᵥ* β))
    (Λ : Lt E n) (f₁ : (tens Λ L₁).FG) (f₂ : (tens Λ L₂).FG)
    (h₁ : ∀ y, y ∈ tens Λ L₁ ↔ ∀ y' ∈ tens Λ L₁, ∃ k : ℤ, ∑ i, EF X (y i) (y' i) = k)
    (h₂ : ∀ y, y ∈ tens Λ L₂ ↔ ∀ y' ∈ tens Λ L₂, ∃ k : ℤ, ∑ i, EF X (y i) (y' i) = k)
    {ψ : Matrix (Fin n) (Fin r) E → ℂ}
    (hψ : ∀ y₁ ∈ tens Λ L₁, ∀ y₂ ∈ tens Λ L₂, ψ = (epsW X w y₁ * conj (epsW X w y₂)) •
      heisH (y₁ - y₂) ((1 / 2 : E) • ((y₁ + y₂) * skew X)) ψ) (x : Matrix (Fin n) (Fin r) E) :
    ψ x = if x ∈ tens Λ (L₁ ⊔ L₂) then
      ψ 0 * cexp (π * I * ((Algebra.trace ℚ E (x * β * ccT x).trace : ℚ) : ℂ)) else 0 := by
  by_cases hx : x ∈ tens Λ (L₁ ⊔ L₂)
  · rw [if_pos hx]
    obtain ⟨y₁, hy₁, y₂, hy₂, e1, e2⟩ := exists_lift hβ Λ hx
    have e2' : (1 / 2 : E) • ((y₁ + y₂) * skew X) = (y₁ - y₂) * β := by rw [e1]; exact e2
    have hrow : ∀ k, (1 / 2 : E) • ((y₁ k + y₂ k) ᵥ* skew X) = (y₁ k - y₂ k) ᵥ* β := by
      intro k; funext a
      have h' := congrFun (congrFun e2' k) a
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        smul_eq_mul] at h'
      simp only [Pi.smul_apply, Matrix.vecMul, dotProduct, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      exact h'
    have hs : ∑ k, EF X (y₁ k) (w • y₁ k) = ∑ k, EF X (y₂ k) (w • y₂ k) :=
      Finset.sum_congr rfl fun k _ => EF_eq_of_graph w hc (hrow k)
    have heps : epsW X w y₁ = epsW X w y₂ := by
      unfold GlobalTheory.SW.epsW
      rw [hs]
    have htr : (∑ k, ∑ a, (x * β) k a * (2 * cc (x k a) - cc (x k a))) = (x * β * ccT x).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, GlobalTheory.SW.ccT, Matrix.transpose_apply,
        Matrix.map_apply]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    have key := congrFun (hψ y₁ hy₁ y₂ hy₂) x
    rw [e2, e1, heps, GlobalTheory.SW.TensVac.epsW_mul_conj, one_smul] at key
    simp only [GlobalTheory.SW.heisH, sub_self] at key
    rw [htr] at key
    exact key
  · rw [if_neg hx]
    by_contra hψx
    apply hx
    have hB : ∀ a b, rowForm X n a b = -rowForm X n b a := by
      intro a b
      rw [rowForm_apply, rowForm_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => GlobalTheory.SW.TensLat.EF_swap X (b k) (a k)
    have h₁' : ∀ y, y ∈ tens Λ L₁ ↔ ∀ y' ∈ tens Λ L₁, ∃ k : ℤ, rowForm X n y y' = k := by
      intro y; simp only [rowForm_apply]; exact h₁ y
    have h₂' : ∀ y, y ∈ tens Λ L₂ ↔ ∀ y' ∈ tens Λ L₂, ∃ k : ℤ, rowForm X n y y' = k := by
      intro y; simp only [rowForm_apply]; exact h₂ y
    have hx' : ∀ y ∈ tens Λ L₁, y ∈ tens Λ L₂ → ∃ k : ℤ, rowForm X n y x = k := by
      intro y hy1 hy2
      have key := congrFun (hψ y hy1 y hy2) x
      rw [GlobalTheory.SW.TensVac.epsW_mul_conj, one_smul, sub_self] at key
      have hyy : (1 / 2 : E) • ((y + y) * skew X) = y * skew X := by
        rw [← two_smul E y, Matrix.smul_mul, smul_smul]; norm_num
      rw [hyy] at key
      simp only [GlobalTheory.SW.heisH, sub_zero] at key
      have hq : Algebra.trace ℚ E (∑ k, ∑ a, (y * skew X) k a *
          (2 * cc (x k a) - cc ((0 : Matrix (Fin n) (Fin r) E) k a))) = -2 * rowForm X n y x := by
        rw [rowForm_apply, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hin : ∑ a, (y * skew X) k a * (2 * cc (x k a) - cc ((0 : Matrix (Fin n) (Fin r) E) k a)) =
            pair (y k ᵥ* skew X) (x k) + pair (y k ᵥ* skew X) (x k) := by
          simp only [pair, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.zero_apply,
            ReciprocityTheory.ChartRestriction.G.FD.cc, map_zero, sub_zero, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [hin, map_add, EF_eq_trace]
        ring
      rw [hq] at key
      have hone : cexp (↑π * I * (((-2 * rowForm X n y x : ℚ)) : ℂ)) = 1 := by
        have h' : ψ x * cexp (↑π * I * (((-2 * rowForm X n y x : ℚ)) : ℂ)) = ψ x * 1 := by
          rw [mul_one]; exact key.symm
        exact mul_left_cancel₀ hψx h'
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hone
      refine ⟨-m, ?_⟩
      have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
      have h2 : (((-2 * rowForm X n y x : ℚ)) : ℂ) = ((2 * m : ℚ) : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [hm]; push_cast; ring
      have h3 : -2 * rowForm X n y x = 2 * m := by exact_mod_cast h2
      push_cast; linarith
    have hmem := mem_sup_of_dual_inf (rowForm X n) hB f₁ f₂ h₁' h₂' hx'
    exact (sup_le (tens_mono Λ le_sup_left) (tens_mono Λ le_sup_right)) hmem
end GlobalTheory.SW.DblVac
