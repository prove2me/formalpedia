-- Prove2me | solution 1 for GlobalTheory.Vert.Check.capDeg_divP_cD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:45:07.81385+00:00
-- url     : https://prove2.me/submissions/8a86ffa1-72ee-4e41-9b95-292e9d53d703

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Check
open Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
namespace GlobalTheory.Vert.Check
theorem _root_.solution (D : (Z.toITh p).VDiv) (Q : (Z.toITh p).Ch) :
    (Z.toITh p).capDeg (Z.toITh p).divP ((Z.toITh p).cD D * Q) = 0 := by
  rw [capDeg_symm, (Z.toITh p).cD_divP, zero_mul, map_zero]
end GlobalTheory.Vert.Check
