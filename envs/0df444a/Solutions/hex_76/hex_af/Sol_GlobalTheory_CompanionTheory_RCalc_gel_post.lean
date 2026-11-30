-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.gel_post
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:36:01.333576+00:00
-- url     : https://prove2.me/submissions/9da3dd35-946c-47a2-998b-e8b27f349dad

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Theorems.hex_6d.hex_23.Thm_GlobalTheory_CompanionTheory_RCalc_fderiv_post
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_CompanionTheory_RCalc_DA_apply
import Theorems.hex_91.hex_cc.Thm_GlobalTheory_CompanionTheory_RCalc_gel_eq
import Theorems.hex_78.hex_5e.Thm_GlobalTheory_CompanionTheory_RCalc_postE_apply
import Theorems.hex_e3.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_Gl_commute
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (L : V →L[ℂ] V) (s : Bool) (m : ℕ) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n}
    (hg : g ∈ GLs n) : gel s m (fun y => L (f y)) g = L (gel s m f g) := by
  have hf' : ContDiffOn ℝ ∞ (fun y => L (f y)) (GLs n) := (L.restrictScalars ℝ).contDiff.comp_contDiffOn hf
  have e : res hf' = postE L (res hf) := Sm_ext fun y hy => by
    rw [res_apply _ hy, postE_apply _ _ hy, res_apply hf hy]
  have hc : Commute (postE (n := n) L) (Gl n V s m) := Gl_commute (fun X => by
    ext h : 1
    refine Sm_ext fun y hy => ?_
    show (postE L (DA n V X h)).1 y = (DA n V X (postE L h)).1 y
    rw [postE_apply _ _ hy, DA_apply _ _ hy, DA_apply _ _ hy, Rd_congr X (fun _ h' => postE_apply L h h') hy]
    exact (fderiv_post L (differentiableAt_of_smooth h.2.1 hy) _).symm) s m
  rw [gel_eq s m hf' hg, gel_eq s m hf hg, e, ← postE_apply L _ hg]
  have := LinearMap.congr_fun hc.eq (res hf)
  exact (congrArg (fun h : Sm n V => h.1 g) this).symm
end GlobalTheory.CompanionTheory.RCalc
