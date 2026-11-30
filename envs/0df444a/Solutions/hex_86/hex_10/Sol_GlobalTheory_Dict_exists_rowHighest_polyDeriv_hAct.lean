-- Prove2me | solution 1 for GlobalTheory.Dict.exists_rowHighest_polyDeriv_hAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:36:31.374249+00:00
-- url     : https://prove2.me/submissions/f2951e3b-d03a-4d8f-be7d-32c03f58f603

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_5f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRowHighestHarmonicPolyDerivUnitaryAction
import Theorems.hex_bb.hex_62.Thm_GlobalTheory_Dict_ColPoly_polyDeriv_comp_linear
import Theorems.hex_eb.hex_16.Thm_GlobalTheory_Dict_ColPoly_polyDeriv_subst
import Theorems.hex_46.hex_b1.Thm_GlobalTheory_Harm_IsHarmonic_colSubst
import Theorems.hex_0c.hex_97.Thm_GlobalTheory_SW_Base_ccT_map
import Theorems.hex_31.hex_d6.Thm_GlobalTheory_ThFr_rowType_rowOf_inl
import Theorems.hex_fb.hex_38.Thm_GlobalTheory_ThFr_rowType_rowOf_inr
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory.Dict.ColPoly
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ h : Matrix (Fin n) (Fin n) E, ccT h * h = 1 → ∀ (k : X.Ψ → Fin q0 → ℕ) (k' : X.Ψ → Fin X.p0 → ℕ), ∀ P ∈ Harm.rowHighest ℂ k k', ∃ P' ∈ Harm.rowHighest ℂ k k', ∀ F : (Fin n → Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ F Set.univ → I2.polyDeriv P (letterDir X hr idx) (fun z => F (hAct X idx h z)) 0 = I2.polyDeriv P' (letterDir X hr idx) F 0 := by
  intro E _ _ _ r X g q0 hr bas idx n _hs _hn h hh k k' P hP
  classical
  let A : X.Ψ → Matrix (Fin n) (Fin n) ℂ := fun t => (h.map (t.1 : E →+* ℂ))ᵀ
  let B : X.Ψ → Matrix (Fin n) (Fin n) ℂ :=
    fun t => h.map (ComplexEmbedding.conjugate (t.1 : E →+* ℂ))
  have hAB : ∀ t, A t * B t = 1 := by
    intro t
    have h1 := congrArg (fun M => M.map (t.1 : E →+* ℂ)) hh
    simp only [Matrix.map_mul, GlobalTheory.SW.Base.ccT_map, Matrix.map_one _ (map_zero _) (map_one _)] at h1
    ext i j
    have h2 := congrFun (congrFun h1 j) i
    simp only [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, ComplexEmbedding.conjugate_coe_eq, Matrix.one_apply] at h2 ⊢
    convert h2 using 1
    · exact Finset.sum_congr rfl fun l _ => by rw [mul_comm]; rfl
    · by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
  let s : Harm.Var X.Ψ q0 X.p0 (Fin n) → Fin n → ℂ :=
    fun l k₁ => rowType X (rowOf X hr (l.1, l.2.1)) (h k₁ l.2.2)
  let j : Harm.Var X.Ψ q0 X.p0 (Fin n) → Fin n → Harm.Var X.Ψ q0 X.p0 (Fin n) :=
    fun l k₁ => (l.1, l.2.1, k₁)
  have hΦ : ∀ l, GlobalTheory.Harm.colSubst A B (MvPolynomial.X l) =
      ∑ k₁, MvPolynomial.C (s l k₁) * MvPolynomial.X (j l k₁) := by
    rintro ⟨t, (a | b), k₀⟩
    · have e : rowType X (t, rowIdx hr (Sum.inl a)) = t.1 := by
        simpa using rowType_rowOf_inl X hr t a
      simp [GlobalTheory.Harm.xForm, GlobalTheory.Harm.rowForm_apply, A, s, j, e]
    · have e : rowType X (t, rowIdx hr (Sum.inr b)) = ComplexEmbedding.conjugate t.1 := by
        simpa using rowType_rowOf_inr X hr t b
      simp [GlobalTheory.Harm.yForm, GlobalTheory.Harm.rowForm_apply, B, s, j, e, ComplexEmbedding.conjugate_coe_eq]
  have hdir : (fun l => hActL X idx h (letterDir X hr idx l)) =
      fun l => ∑ k₁, s l k₁ • letterDir X hr idx (j l k₁) := by
    funext l k₁ i
    show hAct X idx h (letterDir X hr idx l) k₁ i = _
    by_cases hi : i = idx.symm (rowOf X hr (l.1, l.2.1))
    · subst hi
      simp [hAct, letterDir, Pi.single_apply, Finset.sum_apply, s, j, ite_apply, mul_ite,
        Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp only [rowOf_apply] at hi
      simp [hAct, letterDir, Pi.single_apply, Finset.sum_apply, s, j, hi, ite_apply, mul_ite]
  refine ⟨GlobalTheory.Harm.colSubst A B P, GlobalTheory.Harm.colSubst_mem_rowHighest hAB hP, fun F hF => ?_⟩
  have hF' : ContDiff ℂ (⊤ : ℕ∞) F := contDiffOn_univ.1 (hF.contDiffOn uniqueDiffOn_univ)
  have e0 := polyDeriv_comp_linear hF' (hActL X idx h) P (letterDir X hr idx) 0
  rw [map_zero, hdir] at e0
  rw [show (fun z => F (hAct X idx h z)) = fun z => F (hActL X idx h z) from rfl, e0]
  exact (polyDeriv_subst hF' s j (GlobalTheory.Harm.colSubst A B) hΦ (letterDir X hr idx) P 0).symm
end GlobalTheory.Dict
