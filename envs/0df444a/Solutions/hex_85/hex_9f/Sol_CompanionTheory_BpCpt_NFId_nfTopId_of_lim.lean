-- Prove2me | solution 1 for CompanionTheory.BpCpt.NFId.nfTopId_of_lim
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:05.24529+00:00
-- url     : https://prove2.me/submissions/7cf3da86-a8b2-4e2c-b68f-914db682292f

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_d9.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERAsm
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
import Definitions.hex_28.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjS
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
import Theorems.hex_4e.hex_82.Thm_CompanionTheory_BpCpt_NFId_beta_cut_right
import Theorems.hex_1c.hex_5b.Thm_CompanionTheory_BpCpt_NFId_fold_inCC
import Theorems.hex_35.hex_9d.Thm_CompanionTheory_BpCpt_NFId_good_cut
import Theorems.hex_eb.hex_61.Thm_CompanionTheory_BpCpt_NFId_q_expand
import Theorems.hex_57.hex_8f.Thm_CompanionTheory_BpCpt_NFId_q_loc
import Theorems.hex_89.hex_77.Thm_CompanionTheory_BpCpt_NFId_q_symm
import Theorems.hex_ee.hex_d3.Thm_CompanionTheory_BpCpt_NFId_residue_zero_eq_beta_fold
import Theorems.hex_8d.hex_8a.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.BpCpt CompanionTheory.BpCpt.NFId
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (p : KB.Pl P Wp Wq) {χ : ℝ → ℝ} (hχ : C6.IsCut0 χ) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF : CkOn ⊤ (GV P.k P.r) F) {A₁ : ℝ} (hFA : ∀ m : ℕ, InCC A₁ m F) {w : List C.Letter}
    (hw : KB.CutWord P p.l0 w)
    (hth : AB P.k P.r + 2 * ((P.r : ℝ) + 1) *
      ((w.length * (2 * P.r + P.k + 1) + (2 * P.r + P.k + 1 + 5) : ℕ) : ℝ) ≤ A₁)
    (hL : ∀ χ' : ℝ → ℝ, C6.IsCut0 χ' →
      Tendsto (fun ε : ℝ => (p.RR (D.cutF p.T.base χ' F ε) 0 w [] []).re) (𝓝[>] 0) (𝓝 (∫ c, topD p F w c))) :
    NFTopId p χ F w := by
  obtain ⟨δ, hδ, hχ0⟩ := hχ.2.1
  set κ : ℝ := min δ 1 / 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    have : min δ 1 ≤ 1 := min_le_right _ _
    linarith
  have hκδ : κ < δ := by
    have : min δ 1 ≤ δ := min_le_left _ _
    linarith
  have hκδ' : κ * δ ≤ δ := by nlinarith
  set χ₁ : ℝ → ℝ := fun x => χ (x / κ) with hχ₁def
  have hχ₁0 : ∀ x, x < κ * δ → χ₁ x = 0 := fun x hx => hχ0 _ (by rw [div_lt_iff₀ hκ]; linarith)
  have hχ₁1 : ∀ x, κ ≤ x → χ₁ x = 1 := fun x hx => hχ.2.2 _ ((le_div_iff₀ hκ).2 (by linarith))
  have hχ₁ : C6.IsCut0 χ₁ :=
    ⟨hχ.1.comp (contDiff_id.div_const κ), ⟨κ * δ, mul_pos hκ hδ, hχ₁0⟩, fun x hx => hχ₁1 x (hκ1.trans hx)⟩
  have hχ0' : ∀ x, x < κ * δ → χ x = 0 := fun x hx => hχ0 x (lt_of_lt_of_le hx hκδ')
  set χ₂ : ℝ → ℝ := fun x => (χ₁ x + χ x) / 2 with hχ₂def
  have hχ₂0 : ∀ x, x < κ * δ → χ₂ x = 0 := fun x hx => by simp only [hχ₂def, hχ₁0 x hx, hχ0' x hx]; norm_num
  have hχ₂ : C6.IsCut0 χ₂ :=
    ⟨(hχ₁.1.add hχ.1).div_const 2, ⟨κ * δ, mul_pos hκ hδ, hχ₂0⟩, fun x hx => by
      simp only [hχ₂def, hχ₁.2.2 x hx, hχ.2.2 x hx]; norm_num⟩
  set s : ℂ := M.sgn P p.l0 with hsdef
  have hs : conj s = s := by rw [hsdef]; unfold M.sgn; simp
  have hAB : AB P.k P.r ≤ A₁ := le_trans (le_add_of_nonneg_right (by positivity)) hth
  have key : ∀ ε : ℝ, 0 < ε → (beta p.T.base (fold s w F) (D.cutF p.T.base χ F ε)).re =
      (4 * (p.RR (D.cutF p.T.base χ₂ F ε) 0 w [] []).re - (p.RR (D.cutF p.T.base χ₁ F ε) 0 w [] []).re -
        (p.RR (D.cutF p.T.base χ F ε) 0 w [] []).re) / 2 := by
    intro ε hε
    have gA := good_cut p.T.base hχ hχ0' hF hFA hε hth
    have gB := good_cut p.T.base hχ₁ hχ₁0 hF hFA hε hth
    have gS := good_cut p.T.base hχ₂ hχ₂0 hF hFA hε hth
    have hm : 5 + w.length * (2 * P.r + P.k + 1) ≤ w.length * (2 * P.r + P.k + 1) + (2 * P.r + P.k + 1 + 5) := by
      omega
    have e1 := q_expand p.T.base le_rfl s w gB.1 gA.1 (JCx2.sq_inCC_mono le_rfl hm gB.2.1)
      (JCx2.sq_inCC_mono le_rfl hm gA.2.1)
    have e2 := q_expand p.T.base le_rfl s w gS.1 gS.1 (JCx2.sq_inCC_mono le_rfl hm gS.2.1)
      (JCx2.sq_inCC_mono le_rfl hm gS.2.1)
    have e3 : D.cutF p.T.base χ₁ F ε + (1 : ℂ) • D.cutF p.T.base χ F ε =
        D.cutF p.T.base χ₂ F ε + (1 : ℂ) • D.cutF p.T.base χ₂ F ε := by
      funext g
      simp only [D.cutF, Pi.add_apply, one_smul, hχ₂def, ← add_smul]
      congr 1
      push_cast
      ring
    have e4 := q_symm p.T.base le_rfl (mul_pos (mul_pos hκ hδ) hε) hs w gA gB
    rw [e3, e2, e4, q_loc p hF hχ₁ hκδ hχ0 hχ₁1 s w hε] at e1
    rw [residue_zero_eq_beta_fold p gS.1 hw, residue_zero_eq_beta_fold p gB.1 hw, residue_zero_eq_beta_fold p gA.1 hw]
    have e5 := congrArg Complex.re e1
    simp only [Complex.add_re, Complex.conj_re] at e5
    linarith
  have hF5 : InCC (AB P.k P.r) 5 F := JCx2.sq_inCC_mono hAB le_rfl (hFA 5)
  have hH5 : InCC (AB P.k P.r) 5 (fold s w F) := fold_inCC s hF w 5 (JCx2.sq_inCC_mono hAB le_rfl (hFA _))
  have l1 := (Complex.continuous_re.tendsto _).comp (beta_cut_right p.T.base hχ le_rfl hH5 hF5)
  have l2 := ((((hL χ₂ hχ₂).const_mul 4).sub (hL χ₁ hχ₁)).sub (hL χ hχ)).div_const 2
  have l3 : Tendsto (fun ε : ℝ => (beta p.T.base (fold s w F) (D.cutF p.T.base χ F ε)).re) (𝓝[>] 0) _ :=
    l2.congr' (eventually_nhdsWithin_of_forall fun ε hε => (key ε hε).symm)
  have l4 : Tendsto (fun ε : ℝ => (beta p.T.base (fold s w F) (D.cutF p.T.base χ F ε)).re) (𝓝[>] 0)
      (𝓝 (beta p.T.base (fold s w F) F).re) := l1
  have := tendsto_nhds_unique l3 l4
  unfold NFTopId
  rw [residue_zero_eq_beta_fold p hF hw, ← this]
  ring
