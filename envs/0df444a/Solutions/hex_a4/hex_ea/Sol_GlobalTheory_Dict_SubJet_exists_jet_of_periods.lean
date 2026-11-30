-- Prove2me | solution 1 for GlobalTheory.Dict.SubJet.exists_jet_of_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:10:22.736351+00:00
-- url     : https://prove2.me/submissions/aa960d71-de29-4200-b7e3-d1bcbd6be205

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslateJetNeZero
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_13.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBasisSpanEqOfCommensurable
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HermFormDiagonalEq
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CoeffEqZeroOfOrthonormal
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaSublatticeJetNeZero
import Theorems.hex_03.hex_a7.Thm_GlobalTheory_Dict_SubJet_exists_poly_scale
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_ThetaExist_exists_sec_ne_zero
import Theorems.hex_77.hex_75.Thm_GlobalTheory_ThetaJet_exists_sec_ne_zero
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_4d.hex_26.Thm_GlobalTheory_exists_section_jet_ne_zero
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.pderivEval_X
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SubJet
noncomputable section
open Complex ReciprocityTheory.ChartRestriction.G.I2
open scoped Classical
namespace GlobalTheory.Dict.SubJet
theorem _root_.solution {ι A : Type} [Fintype ι] [AddCommGroup A] (p : A →+ EuclideanSpace ℂ ι)
    (hp : Function.Injective p) (b : Module.Basis (Fin (2 * Fintype.card ι)) ℝ (EuclideanSpace ℂ ι))
    (hb : ∀ y, y ∈ lat b ↔ ∃ a, p a = y) (hint : ∀ a a', ∃ k : ℤ, (Hf (p a) (p a')).im = k)
    (hperf : ∀ φ : A →+ ℤ, ∃ a, ∀ a', (φ a' : ℝ) = (Hf (p a) (p a')).im) (Q : A → ℝ)
    (hQ : ∀ a a', ∃ k : ℤ, Q (a + a') = Q a + Q a' - (Hf (p a) (p a')).im + 2 * k)
    (q : ℕ) (P : MvPolynomial ι ℂ) (hP : P ≠ 0) (hq : 3 * P.totalDegree + 2 ≤ q) {s : ℂ} (hs : s ≠ 0) :
    ∃ G : EuclideanSpace ℂ ι → ℂ, Differentiable ℂ G ∧
      (∀ a v, G (v + p a) = cexp (Real.pi * I * (q * Q a : ℝ)) *
        cexp (q * Real.pi * Hf v (p a) + q * Real.pi * Hf (p a) (p a) / 2) * G v) ∧
      polyDeriv P (fun i => s • EuclideanSpace.single i 1) G 0 ≠ 0 := by
  let Y : GT ι :=
    { b := b
      integral := fun x y hx hy => by
        obtain ⟨a, rfl⟩ := (hb x).1 hx
        obtain ⟨a', rfl⟩ := (hb y).1 hy
        exact hint a a'
      perfect := fun φ => by
        obtain ⟨a, ha⟩ := hperf (φ.comp (p.codRestrict (lat b) fun a => (hb _).2 ⟨a, rfl⟩))
        refine ⟨p a, (hb _).2 ⟨a, rfl⟩, ?_⟩
        rintro ⟨y, hy⟩
        obtain ⟨a', rfl⟩ := (hb y).1 hy
        exact ha a'
      ka := fun y => cexp (Real.pi * I * Q (Function.invFun p y))
      ka_abs := fun x _ => by
        rw [Complex.norm_exp]
        simp }
  have hka : ∀ a, Y.ka (p a) = cexp (Real.pi * I * Q a) := fun a => by
    simp only [Y, Function.leftInverse_invFun hp a]
  have hC : FPw.Coc Y 1 := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := (hb x).1 hx
    obtain ⟨a', rfl⟩ := (hb y).1 hy
    obtain ⟨k, hk⟩ := hQ a a'
    rw [← map_add, hka, hka, hka, hk, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    push_cast
    ring
  obtain ⟨θ, hθ, h0⟩ := GlobalTheory.ThetaExist.exists_sec_ne_zero Y hC
  obtain ⟨P', hsup, hP'⟩ := exists_poly_scale (W := EuclideanSpace ℂ ι) P hs
  have hne : P' ≠ 0 := by
    rwa [Ne, ← MvPolynomial.support_eq_empty, hsup, MvPolynomial.support_eq_empty]
  have hdeg : P'.totalDegree ≤ P.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [hsup]
  obtain ⟨G, hG, hlaw, hG0⟩ := exists_section_jet_ne_zero Y θ hθ h0 _ q hq P' hne hdeg
  refine ⟨G, hG, fun a v => ?_, by rw [hP']; exact hG0⟩
  rw [hlaw (p a) ((hb _).2 ⟨a, rfl⟩) v, hka, ← Complex.exp_nat_mul]
  congr 3
  push_cast
  ring
end GlobalTheory.Dict.SubJet
