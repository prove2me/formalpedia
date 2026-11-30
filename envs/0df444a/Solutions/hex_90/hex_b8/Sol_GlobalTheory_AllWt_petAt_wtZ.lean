-- Prove2me | solution 1 for GlobalTheory.AllWt.petAt_wtZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:25.020127+00:00
-- url     : https://prove2.me/submissions/ec4d88f7-2380-4624-a1d1-616387280fa4

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Theorems.hex_47.hex_13.Thm_GlobalTheory_AllWt_ptN_nonneg
import Theorems.hex_e0.hex_d6.Thm_GlobalTheory_AllWt_lieFacZ_wtZ
import Theorems.hex_8c.hex_2f.Thm_Formalism_L2_Pj_pnorm_eq_of_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt
open NumberField IsDedekindDomain MeasureTheory Module
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable {r : ℕ}
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ) {D : D7}
namespace GlobalTheory.AllWt
theorem _root_.solution {σ : c.F →+* ℂ} (V : HSp D) (dict : GA D V → Σ k, Frame ((U σ).X k).Ψ r) (mu : GA D V → ℂ)
    (hm : MuUnit V dict mu) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (h : JMemL2 V σ (rdC U σ a n) dict mu) {f : Rul Xo c}
    (hf : f ∈ cusp Xo c U a n) : petAt (U σ) x V dict (muQ1 V) (wtZ a n) f = l2C U σ V dict mu x a n h f := by
  rw [l2C, dif_pos hf, petAt, lieFacZ_wtZ]
  congr 1
  show _ = ‖(h ⟨f, hf⟩).toLp _‖
  rw [Lp.norm_toLp, petE]
  congr 1
  refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (ptN_nonneg _ _ _), ptN, pnorm_eq_of_unit _ _ _ _ (hm.2.2.2 _)]
  show _ = ‖mu q.out * rdU (U σ) f (dict q.out).1 (dict q.out).2‖
  rw [norm_mul, hm.2.1, one_mul]
end GlobalTheory.AllWt
