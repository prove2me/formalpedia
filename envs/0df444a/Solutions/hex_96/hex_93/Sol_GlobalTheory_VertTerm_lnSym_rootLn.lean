-- Prove2me | solution 1 for GlobalTheory.VertTerm.lnSym_rootLn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T06:58:01.627889+00:00
-- url     : https://prove2.me/submissions/01289f90-eece-4c46-b795-0748d36849c9

import Mathlib
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousEvIdxQ
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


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
namespace GlobalTheory.VertTerm
theorem _root_.solution (a : ℕ → Bool) (R : Option ℝ) (y : Rt D.what₂.Tau N) :
    lnSym a R (rootLn S y) = rootSym S.Dw a R (tauEmb D y.1) y.2 := by
  unfold rootLn rootSym
  split_ifs <;> rfl
end GlobalTheory.VertTerm
