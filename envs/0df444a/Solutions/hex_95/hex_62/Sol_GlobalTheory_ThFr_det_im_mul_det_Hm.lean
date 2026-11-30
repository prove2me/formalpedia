-- Prove2me | solution 1 for GlobalTheory.ThFr.det_im_mul_det_Hm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:14:43.334234+00:00
-- url     : https://prove2.me/submissions/0621e29f-8ebb-4b59-a2de-0d2b6d827f51

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Theorems.hex_18.hex_c4.Thm_GlobalTheory_ThFr_imInv_mul_im
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
variable {bas}
variable (hs : IsSympl X bas) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
include hs hx
namespace GlobalTheory.ThFr
theorem _root_.solution :
    (((tauMat X bas idx x).map Complex.im).det : ℂ) * (Hm X bas idx x).det =
      ((‖(hMat X bas idx x).det‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := congrArg det (imInv_mul_im idx hs hx)
  have h2 : ((tauMat X bas idx x).map (fun z => (z.im : ℂ))).det =
      (((tauMat X bas idx x).map Complex.im).det : ℂ) :=
    (Complex.ofRealHom.map_det _).symm
  have h3 : ((hMat X bas idx x).map conj).det = conj (hMat X bas idx x).det :=
    ((starRingEnd ℂ).map_det _).symm
  rw [det_mul, h2, det_one] at h1
  rw [Hm, det_mul, det_mul, det_transpose, h3, ← normSq_eq_norm_sq, ← mul_conj]
  linear_combination (hMat X bas idx x).det * conj (hMat X bas idx x).det * h1
end GlobalTheory.ThFr
