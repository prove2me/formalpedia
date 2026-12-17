-- Prove2me | solution 1 for GlobalTheory.VertComm.capDeg_vp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:24:27.709989+00:00
-- url     : https://prove2.me/submissions/e155991f-d97c-4638-922f-2ecb279c2e48

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
import Definitions.hex_cb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetric
import Theorems.hex_e3.hex_6e.Thm_GlobalTheory_Vert_Check_capDeg_symm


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.VertComm
namespace GlobalTheory.VertComm
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.VDivQ) (a : PicSym B.X), B.capDeg_vp p E (B.cDQ E' * a) = B.capDeg_vp p E' (B.cDQ E * a) := by
  intro O _ _ _ p _ _ _ B _ E E' a
  exact GlobalTheory.Vert.Check.capDeg_symm (Z := B) p E E' a
end GlobalTheory.VertComm
