-- Prove2me | solution 1 for GlobalTheory.CompHt.isCompHeight_compHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:33:00.221949+00:00
-- url     : https://prove2.me/submissions/e4fb33a9-fe4a-42b4-b908-02087f04e84a

import Mathlib
import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_23.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EqualVolumeMeanCorrection
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Theorems.hex_a6.hex_42.Thm_GlobalTheory_CompHt_exists_isFrame
import Theorems.hex_cb.hex_ff.Thm_GlobalTheory_CompHt_conj_comp_ne
import Theorems.hex_94.hex_26.Thm_GlobalTheory_CompHt_petOn_conj
import Theorems.hex_3c.hex_c1.Thm_Formalism_GradedWeylDivisibility_compDeg
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_CompHt_exists_isImageHeight_iff
import Theorems.hex_a1.hex_52.Thm_GlobalTheory_CompHt_isImageHeight_imageHeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt
open scoped ENNReal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ) {D : D7} (V : (c.F →+* ℂ) → HSp D)
  (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r)
variable {U x V dict}
namespace GlobalTheory.CompHt
theorem _root_.solution {Z : Comp Xo c} {G : WTZ E} (h : GoodOn U x V dict Z G) (hd : 0 < compDeg U Z G) :
    IsCompHeight U x V dict Z G (compHeight U x V dict Z G) :=
  isImageHeight_imageHeight (exists_isImageHeight_iff.2
    ⟨exists_isFrame (Nm := normOn U x V dict Z G) conj_comp_ne (fun σ f => petOn_conj U x V dict Z G σ f) h.1 h.2.1 h.2.2, hd⟩)
end GlobalTheory.CompHt
