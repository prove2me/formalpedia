-- Prove2me | solution 1 for GlobalTheory.TautDensity.posDef_gramMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:16:21.802596+00:00
-- url     : https://prove2.me/submissions/7e7c7a38-9ea6-4584-ba84-aa86650f6511

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue
import Theorems.hex_73.hex_24.Thm_GlobalTheory_TautDensity_gramMat_eq
import Theorems.hex_3f.hex_b8.Thm_GlobalTheory_TautDensity_det_frameMat
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TautDensity
namespace GlobalTheory.TautDensity
theorem _root_.solution (w : ReciprocityTheory.L2DbarEstimates.V 1) : (gramMat w).PosDef := by
  rw [gramMat_eq]
  exact posDef_chg ((isUnit_iff_isUnit_det _).2 (by rw [det_frameMat]; exact isUnit_one)) PosDef.one
end GlobalTheory.TautDensity
