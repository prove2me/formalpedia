-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.dbar_ka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:28:41.117996+00:00
-- url     : https://prove2.me/submissions/c194d2c8-3515-4463-b7b2-6ca7d526a3a9

import Definitions.hex_7f.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfA
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_aa.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_wdb_mul
import Theorems.hex_9a.hex_d7.Thm_ReciprocityTheory_L2DbarEstimates_wdb_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
open NumberField Complex Matrix Topology Filter MeasureTheory Set ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r)
private lemma wdb_holo_lemma {n : ℕ} (j : Fin n) {g : V n → ℂ} {y : V n}
    (hg : DifferentiableAt ℂ g y) : wdb n j g y = 0 := by
  unfold wdb
  rw [hg.fderiv_restrictScalars ℝ]
  have hI : ∀ A : ℂ, Complex.I * (Complex.I * A) = -A := fun A => by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  simp [hI]
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
open NumberField Complex Matrix Topology Filter MeasureTheory Set ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
theorem _root_.solution (bb : ℝ) {f0 : Frame X.Ψ r → ℂ} (hf0 : DifferentiableOn ℂ f0 X.dom) {y : V (nd X)}
    (hy : y ∈ OmF X x0) (ξ : Fin (nd X) → ℂ) :
    ∑ j, wdb (nd X) j (fun z => (kaF X x0 bb z : ℂ) * f0 (cpt X x0 z)) y * conj (ξ j) =
      ((-bb * kaF X x0 bb y : ℝ) : ℂ) * f0 (cpt X x0 y) *
        conj (∑ j, wd (nd X) j (fun w => ((rhF X x0 w : ℝ) : ℂ)) y * ξ j) := by
  have hn : ∀ τ a b, Differentiable ℂ fun z : V (nd X) => nmat X z τ a b := by
    intro τ a b
    by_cases h : b < a
    · simp only [nmat, dif_pos h]
      first
        | fun_prop
        | exact (EuclideanSpace.proj _).differentiable
    · by_cases h' : a = b
      · simp only [nmat, dif_neg h, if_pos h']
        exact differentiable_const _
      · simp only [nmat, dif_neg h, if_neg h']
        exact differentiable_const _
  have hcpt : Differentiable ℂ (cpt X x0) := by
    refine differentiable_pi.2 fun τ => differentiable_pi.2 fun a => differentiable_pi.2 fun b => ?_
    simp only [cpt, rmul, mat, Matrix.mul_apply, Matrix.of_apply]
    exact Differentiable.fun_sum fun k _ => (hn τ k b).const_mul _
  have hF : DifferentiableAt ℂ (fun z => f0 (cpt X x0 z)) y :=
    ((hf0 (cpt X x0 y) hy).comp y (hcpt y).differentiableWithinAt (fun z hz => hz)).differentiableAt
      ((isOpen_OmF (X := X) (x0 := x0)).mem_nhds hy)
  have hcR : Differentiable ℝ (cpt X x0) := hcpt.restrictScalars ℝ
  have hdm : ∀ τ i, Differentiable ℝ fun z => dmin X.Gm (cpt X x0 z) τ i := by
    intro τ i
    simp only [dmin, lminor, ReciprocityTheory.ChartRestriction.G.FD.gram, hermC, ReciprocityTheory.ChartRestriction.G.FD.col, mat,
      Matrix.det_apply', Matrix.submatrix_apply, Matrix.of_apply, ← Complex.conjCLE_apply]
    fun_prop
  have hne : ∀ τ, dmin X.Gm (cpt X x0 y) τ ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ ≠ 0 := by
    intro τ h0
    have h1 := (hy τ).2 ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩
    rw [h0] at h1
    simp at h1
  have hrh : DifferentiableAt ℝ (rhF X x0) y := by
    have h2 : rhF X x0 = fun z =>
        -∑ τ, Real.log ‖dmin X.Gm (cpt X x0 z) τ ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩‖ := rfl
    rw [h2]
    refine (DifferentiableAt.fun_sum fun τ _ => ?_).neg
    exact (((hdm τ _).differentiableAt).norm ℂ (hne τ)).log (norm_ne_zero_iff.mpr (hne τ))
  have hR' : HasFDerivAt (rhF X x0) (fderiv ℝ (rhF X x0) y) y := hrh.hasFDerivAt
  have hK : HasFDerivAt (fun z => ((kaF X x0 bb z : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (-bb * rhF X x0 y) • ((-bb) • fderiv ℝ (rhF X x0) y))) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y ((hR'.const_mul (-bb)).exp)
  have hka : DifferentiableAt ℝ (kaF X x0 bb) y := ((hR'.const_mul (-bb)).exp).differentiableAt
  have hRc : HasFDerivAt (fun w => ((rhF X x0 w : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (rhF X x0) y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hR'
  have hwd : ∀ j, wd (nd X) j (fun z => ((kaF X x0 bb z : ℝ) : ℂ)) y =
      ((-bb * kaF X x0 bb y : ℝ) : ℂ) * wd (nd X) j (fun w => ((rhF X x0 w : ℝ) : ℂ)) y := by
    intro j
    unfold wd
    rw [hK.fderiv, hRc.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, kaF]
    push_cast
    ring
  have hw : ∀ j, wdb (nd X) j (fun z => (kaF X x0 bb z : ℂ) * f0 (cpt X x0 z)) y =
      ((-bb * kaF X x0 bb y : ℝ) : ℂ) * f0 (cpt X x0 y) *
        conj (wd (nd X) j (fun w => ((rhF X x0 w : ℝ) : ℂ)) y) := by
    intro j
    rw [wdb_mul hK.differentiableAt (hF.restrictScalars ℝ), wdb_holo_lemma j hF, wdb_ofReal hka,
      hwd j, map_mul, Complex.conj_ofReal]
    ring
  simp only [hw, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
