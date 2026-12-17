-- Prove2me | solution 1 for GlobalTheory.FlatLine.Model.flatExistsAt_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:18.246324+00:00
-- url     : https://prove2.me/submissions/8bbe57b7-0d91-49ad-86e8-136b35abfba0

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
import Theorems.hex_da.hex_4c.Thm_GlobalTheory_FlatLine_Model_nonempty_psi
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_FlatLine_FlatDegree_c1_eq
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_FlatLine_FlatExistsAt_c1_eq
import Theorems.hex_ee.hex_61.Thm_GlobalTheory_GeomIrr_compNe_and_exists_fnAlgClosed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine GlobalTheory.FlatLine.Model
open NumberField IsDedekindDomain Module AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
namespace GlobalTheory.FlatLine.Model
theorem _root_.solution (hpq : 1 ≤ Dw.p + Dw.q) {a b : ℝ} (ha : FlatExistsAt U x a) (hb : FlatExistsAt U x b) :
    a = b := by
  have hne := (GlobalTheory.GeomIrr.compNe_and_exists_fnAlgClosed E H Dw l Xo c hpq).1
  obtain ⟨τ⟩ := nonempty_psi H
  rw [← ha.c1_eq hne τ, hb.c1_eq hne τ]
end GlobalTheory.FlatLine.Model
