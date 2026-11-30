-- Prove2me | solution 1 for GlobalTheory.FlatLine.ConstSec.evR_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:10:12.048248+00:00
-- url     : https://prove2.me/submissions/65b0d343-6c23-4007-8c2b-b7ea34db966b

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BeSumStatementIffDefectSumBound
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Theorems.hex_fb.hex_b4.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_evR_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable {c : Coeff l}
variable {Xo : Moduli Dw l}
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
open GlobalTheory.FlatLine.ConstSec
variable {U x} {Z : Comp Xo c} {la la' : Weight Dw} {δ δ' : HeightOneSpectrum (𝓞 c.F) → ℝ}
variable (s : ConstSec U x Z la δ)
namespace GlobalTheory.FlatLine.ConstSec
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] {y : FrPt Xo c S} (h : LiesOn Z y) (ht : Tested y) :
    evR Xo c s.sig y * evR Xo c s.inv y = 1 := by
  rw [← cspB_evR_mul, s.mul_inv, evR_idem h ht]
end GlobalTheory.FlatLine.ConstSec
