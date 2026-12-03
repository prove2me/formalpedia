-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.MI.Wf_rmul_UF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:12:14.224149+00:00
-- url     : https://prove2.me/submissions/43b6c34b-c0a0-4cce-a77d-3de291e024db

import Definitions.hex_bb.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfH
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_a8.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfI
import Theorems.hex_3c.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_sgn_mul_self
import Theorems.hex_42.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_CmatSet_diag_smul
import Theorems.hex_5c.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_CmatSet_upper
import Theorems.hex_b3.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_CmatSet_det
import Theorems.hex_e3.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_mem_CmatSet_iff_Cy
import Theorems.hex_44.hex_2b.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI__0_upper_9db1d5f297f4
import Theorems.hex_12.hex_ba.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI__0_det_6ea7967b69c5
import Theorems.hex_6d.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_gram_rmul_eq
import Theorems.hex_db.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_UF_mem
import Theorems.hex_d5.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_gram_upper_unique
import Theorems.hex_92.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_dmin_rmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
private lemma mem_dom_rmul {y b : Frame X.Ψ r} (hy : y ∈ X.dom) (hb : b ∈ Bor X.Ψ r) :
    rmul y b ∈ X.dom := by
  simp only [Data.dom, GG, Set.mem_setOf_eq] at hy ⊢
  simp only [Bor, Set.mem_setOf_eq] at hb
  intro τ
  obtain ⟨hdet, hpos⟩ := hy τ
  obtain ⟨hbdet, hbup⟩ := hb τ
  have hup : (mat b τ).BlockTriangular id := fun a c h => hbup a c h
  have hdiag : ∀ a, mat b τ a a ≠ 0 := by
    have h := hbdet
    rw [Matrix.det_of_upperTriangular hup] at h
    exact fun a => Finset.prod_ne_zero_iff.1 h a (Finset.mem_univ a)
  refine ⟨?_, fun i => ?_⟩
  · show (mat y τ * mat b τ).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero hdet hbdet
  · have hb2 : b ∈ Bor X.Ψ r := fun τ' => hb τ'
    rw [dmin_rmul (X := X) y hb2 τ i]
    set p := ∏ j : Fin i, mat b τ (Fin.castLE (Nat.le_of_lt_succ i.isLt) j)
      (Fin.castLE (Nat.le_of_lt_succ i.isLt) j) with hp
    have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hdiag _
    have e : p * dmin X.Gm y τ i * conj p = (Complex.normSq p : ℂ) * dmin X.Gm y τ i := by
      rw [← Complex.mul_conj]
      ring
    rw [e, Complex.re_ofReal_mul]
    have hn : 0 < Complex.normSq p := Complex.normSq_pos.2 hp0
    have h3 := hpos i
    nlinarith
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
theorem _root_.solution {y : Frame X.Ψ r} (hy : y ∈ X.dom) {y' : UpI X.Ψ r → ℂ} (hy' : ∀ τ b, y' (dI τ b) ≠ 0) :
    Wf X (rmul y (UF X y')) = (Cy X.Ψ r).indicator 1 (Lβ (β0 X y) y') := by
  have hb := UF_mem X hy'
  have hdom : rmul y (UF X y') ∈ X.dom := mem_dom_rmul X hy hb
  have hb' := hb
  simp only [Bor, Set.mem_setOf_eq] at hb'
  have hβu : ∀ τ, (β0 X y τ).BlockTriangular id := fun τ => β0_upper X hy τ
  have key : rmul y (UF X y') ∈ SW X ↔ Lβ (β0 X y) y' ∈ Cy X.Ψ r := by
    rw [← mem_CmatSet_iff_Cy X (β0 X y) hβu y']
    constructor
    · rintro ⟨-, β, hβ, hg⟩
      have hU : ∀ τ, (mat (UF X y') τ).BlockTriangular id := fun τ a c h => (hb' τ).2 a c h
      have hD : ∀ τ, ∃ D : Fin r → ℂ, (∀ a, ‖D a‖ = 1) ∧
          mat β τ = diagonal D * (β0 X y τ * mat (UF X y') τ) := by
        intro τ
        refine gram_upper_unique (ε := fun a => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ)) (fun a => sgn_mul_self X.p0 a)
          ((hβu τ).mul (hU τ)) (CmatSet_upper X hβ τ) ?_ (CmatSet_det X hβ τ) ?_
        · rw [Matrix.det_mul]
          exact mul_ne_zero (β0_det X hy τ) (hb' τ).1
        · exact (hg τ).symm.trans (gram_rmul_eq X hy τ)
      choose D hD1 hD2 using hD
      have e : (fun τ => (β0 X y τ * Umat y' τ : Matrix (Fin r) (Fin r) ℂ)) =
          fun τ => (diagonal (fun a => conj (D τ a)) * mat β τ : Matrix (Fin r) (Fin r) ℂ) := by
        funext τ
        have h1 : (fun a => conj (D τ a) * D τ a) = fun _ => (1 : ℂ) := by
          funext a
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hD1 τ a]
          norm_num
        rw [hD2 τ, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, h1, Matrix.diagonal_one, Matrix.one_mul]
        rfl
      rw [e]
      exact CmatSet_diag_smul X (D := fun τ a => conj (D τ a)) hβ (fun τ a => by simpa using hD1 τ a)
    · intro h
      exact ⟨hdom, fun τ => (β0 X y τ * Umat y' τ : Matrix (Fin r) (Fin r) ℂ), h, fun τ => gram_rmul_eq X hy τ⟩
  unfold Wf
  by_cases h : Lβ (β0 X y) y' ∈ Cy X.Ψ r
  · have h2 := key.2 h
    simp [Set.indicator_apply, h, h2]
  · have h2 : rmul y (UF X y') ∉ SW X := fun h' => h (key.1 h')
    simp [Set.indicator_apply, h, h2]
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
