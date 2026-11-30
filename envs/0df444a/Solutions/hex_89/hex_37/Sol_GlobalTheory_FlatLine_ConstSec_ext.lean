-- Prove2me | solution 1 for GlobalTheory.FlatLine.ConstSec.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:40.180604+00:00
-- url     : https://prove2.me/submissions/3750f167-7364-43ff-b9ae-5c29bc786793

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BeSumStatementIffDefectSumBound
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero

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
namespace GlobalTheory.FlatLine.ConstSec
theorem _root_.solution {s t : ConstSec U x Z la δ} (h : s.sig = t.sig) : s = t := by
  have h1 : s.inv = t.inv :=
    calc s.inv = t.sig * t.inv * s.inv := by rw [t.mul_inv, s.idem_inv]
      _ = s.sig * s.inv * t.inv := by rw [h, mul_right_comm]
      _ = t.inv := by rw [s.mul_inv, t.idem_inv]
  have h2 : s.cInf = t.cInf := funext fun σ =>
    Set.singleton_injective ((s.norm_inf σ).symm.trans (h ▸ t.norm_inf σ))
  have h3 : s.rho_vw = t.rho_vw := funext fun w => by
    have := Set.singleton_injective ((s.val_fin w).symm.trans (h ▸ t.val_fin w))
    exact add_left_cancel (EReal.coe_eq_coe_iff.1 this)
  cases s; cases t
  congr
end GlobalTheory.FlatLine.ConstSec
