-- Prove2me | solution 1 for GlobalTheory.AllWt.petE_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:51.901127+00:00
-- url     : https://prove2.me/submissions/db4995c6-48f7-444f-ab4e-647001dcf9e9

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Theorems.hex_c5.hex_8f.Thm_GlobalTheory_AllWt_petE_le_supE
import Theorems.hex_2e.hex_23.Thm_Formalism_L2_Pj_supE_ne_top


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
variable {r : ℕ} {Cp : Type} {X : Cp → Data E r} {D : D7} (V : HSp D) (dict : GA D V → Σ k, Frame (X k).Ψ r)
variable (μ : Measure (AutQ V))
namespace GlobalTheory.AllWt
theorem _root_.solution [Fintype Cp] (hμ : μ Set.univ ≤ 1) (hd : ∀ g, (dict g).2 ∈ (X (dict g).1).dom)
    {la : ∀ k, Wt (X k).Ψ r} {P : FDSec X} (hP : P ∈ holSub X la) : petE V dict μ la P ≠ ⊤ :=
  ne_top_of_le_ne_top (supE_ne_top X la hP) (petE_le_supE V dict μ hμ hd la P)
end GlobalTheory.AllWt
