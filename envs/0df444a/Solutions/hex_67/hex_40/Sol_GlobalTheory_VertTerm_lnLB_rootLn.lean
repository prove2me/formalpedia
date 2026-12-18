-- Prove2me | solution 1 for GlobalTheory.VertTerm.lnLB_rootLn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T06:59:12.333488+00:00
-- url     : https://prove2.me/submissions/ae9121ff-a89d-42ee-aa52-18b120a1d49f

import Mathlib
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousEvIdxQ
import Theorems.hex_3e.hex_2d.Thm_GlobalTheory_PairTerm_lnLB_false
import Theorems.hex_9f.hex_e4.Thm_GlobalTheory_PairTerm_lnLB_true
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertTerm
open GlobalTheory.PairTerm GlobalTheory.TrivFlag
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)
variable {S} {κ : Lv A} {p : ℕ} [Fact p.Prime] {hp : p.Prime}
  {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits} (z : AdmAt S κ hp hW) (jc : KW p →+* ℂ)
namespace GlobalTheory.VertTerm
theorem _root_.solution (b : Bool) (y : Rt D.what₂.Tau N) : lnLB z b (rootLn S y) = rootOf z jc (b, y) := by
  unfold rootLn rootOf admitted.rootLB
  split_ifs
  · exact lnLB_false z b _
  · exact lnLB_true z b _
end GlobalTheory.VertTerm
