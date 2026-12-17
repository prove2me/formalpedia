-- Prove2me | solution 1 for GlobalTheory.T.cap_degree_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:43.748917+00:00
-- url     : https://prove2.me/submissions/9f589b95-6e2e-4a0a-9baa-1801c4097680

import Mathlib
import Definitions.hex_cb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetric
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_be.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetricStatement
import Theorems.hex_bf.hex_aa.Thm_GlobalTheory_VertComm_capDeg_vp_comm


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.VDivQ) (a : PicSym B.X), B.capDeg_vp p E (B.cDQ E' * a) = B.capDeg_vp p E' (B.cDQ E * a) := by
  first | exact @GlobalTheory.VertComm.capDeg_vp_comm | exact GlobalTheory.VertComm.capDeg_vp_comm | (intros; apply GlobalTheory.VertComm.capDeg_vp_comm <;> assumption)
end _root_.GlobalTheory.T
