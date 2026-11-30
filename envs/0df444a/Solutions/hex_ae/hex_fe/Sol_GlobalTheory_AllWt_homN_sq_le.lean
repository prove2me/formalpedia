-- Prove2me | solution 1 for GlobalTheory.AllWt.homN_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:58:26.419104+00:00
-- url     : https://prove2.me/submissions/c86b5e55-a135-4a03-af64-17ee40ad73ef

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Theorems.hex_47.hex_13.Thm_GlobalTheory_AllWt_ptN_nonneg
import Theorems.hex_af.hex_5a.Thm_GlobalTheory_AllWt_petE_ne_top
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_AllWt_bergE_le_iff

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
variable {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
variable {D : D7} (V : HSp D) (dict : GA D V → Σ k, Frame (U.X k).Ψ r)
variable (μ : Measure (AutQ V))
namespace GlobalTheory.AllWt
theorem _root_.solution {G : WTZ E} (hμ : μ Set.univ ≤ 1) (hd : ∀ g, (dict g).2 ∈ (U.X (dict g).1).dom) (y : FPt U.X)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : bergE V dict μ (modelWt U G) y ≤ ENNReal.ofReal B) {f : Rul Xo c}
    (hf : rdU U f ∈ holSub U.X (modelWt U G)) :
    homN U x G f ⟨y.1, y.2.1⟩ ^ 2 ≤ B * petAt U x V dict μ G f ^ 2 := by
  have hfin := petE_ne_top V dict μ hμ hd hf
  have h := (bergE_le_iff V dict μ (fun P hP => petE_ne_top V dict μ hμ hd hP) y ENNReal.ofReal_ne_top).1 hB _ hf
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin)) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (ptN_nonneg _ _ _), ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0,
    ENNReal.toReal_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (lieFacZ Dw x G))
  unfold homN petAt
  nlinarith [h3]
end GlobalTheory.AllWt
