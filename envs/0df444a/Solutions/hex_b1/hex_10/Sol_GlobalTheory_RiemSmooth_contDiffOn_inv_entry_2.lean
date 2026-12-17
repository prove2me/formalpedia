-- Prove2me | solution 2 for GlobalTheory.RiemSmooth.contDiffOn_inv_entry
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:17:39.465433+00:00
-- url     : https://prove2.me/submissions/4fb29e31-19a8-4ce8-b195-b670399e901a

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndex
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_52.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFamilyChartDomain
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ArcQ
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RiemSmooth
theorem _root_.solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ} {s : Set X} (h : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (k a : ι) :
    ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ k a) s := by
  have hdet' : ∀ (B : X → Matrix ι ι ℝ), (∀ k l, ContDiffOn ℝ ∞ (fun z => B z k l) s) →
      ContDiffOn ℝ ∞ (fun z => (B z).det) s := by
    intro B hB
    simp only [Matrix.det_apply]
    apply ContDiffOn.sum; intro σ _
    simp only [Units.smul_def, zsmul_eq_mul]
    exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hB _ _)
  have hadj : ContDiffOn ℝ ∞ (fun z => (M z).adjugate k a) s := by
    simp only [Matrix.adjugate_apply]
    apply hdet'
    intro i j
    simp only [Matrix.updateRow_apply]
    by_cases hia : i = a
    · simp only [hia, if_true]; exact contDiffOn_const
    · simp only [hia, if_false]; exact h i j
  have hinv : ContDiffOn ℝ ∞ (fun z => ((M z).det)⁻¹) s :=
    (hdet' M h).inv (fun z hz => hdet z hz)
  refine (hinv.mul hadj).congr fun z hz => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
