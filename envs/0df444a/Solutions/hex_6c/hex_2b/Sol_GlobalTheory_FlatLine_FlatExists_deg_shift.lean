-- Prove2me | solution 1 for GlobalTheory.FlatLine.FlatExists.deg_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:03:11.172008+00:00
-- url     : https://prove2.me/submissions/e61d1998-3f06-47c6-9593-9e87cf3c115a

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BeSumStatementIffDefectSumBound
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Theorems.hex_7d.hex_c6.Thm_GlobalTheory_FlatLine_FlatSec_shift_spec
import Theorems.hex_91.hex_41.Thm_GlobalTheory_FlatLine_FlatExists_deg_eq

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
variable {U x}
namespace GlobalTheory.FlatLine
namespace FlatExists
theorem _root_.solution (h : FlatExists U x) {Z : Comp Xo c} (hp : HasPts U Z) (s : ∀ τ, FlatSec U x Z τ)
    (w : Psi H → ℤ) : (FlatSec.shift hp s w).deg = ∑ τ, w τ * c1 U x τ := by
  rw [(FlatSec.shift_spec hp s w).2.2.2]
  exact Finset.sum_congr rfl fun τ _ => by rw [h.deg_eq (s τ) τ, neg_neg]
end FlatExists
end GlobalTheory.FlatLine
