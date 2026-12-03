-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_norm_eval_rep_f288be6dd7c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:44:31.322697+00:00
-- url     : https://prove2.me/submissions/2e8e6f75-ff0a-48bb-9f92-3dc7e797fde2

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Theorems.hex_bc.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_secNormAt_eq_429157f90201

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {s : Ω} (hs : s ∈ chartLat y A.a m)
    {c : ∀ k, ι k} {d e : K → ℕ} {G : MRing ι} (he : ∀ k, (e k : ℤ) = d k + m * A.a k) (hG : IsMultiHomog G e)
    (hGy : aeval y G = s * aeval y (chartMon c d)) {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) :
    ‖eval x (map (Int.castRingHom ℂ) G)‖ =
      secNormAt y A m s x * ‖eval x (map (Int.castRingHom ℂ) (chartMon c d))‖ * A.h x ^ m := by
  rw [secNormAt_eq hs hx, val_spec hs hx ⟨e, d, hG, homog_chartMon c d, he, hGy⟩, norm_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (A.pos x hx.1).le]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
