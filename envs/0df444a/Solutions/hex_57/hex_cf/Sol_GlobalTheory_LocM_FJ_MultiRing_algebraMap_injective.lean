-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.MultiRing.algebraMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:26:59.6974+00:00
-- url     : https://prove2.me/submissions/7ce22d42-350d-40c6-b0f2-392286d57c06

import Mathlib
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Definitions.hex_f1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffPowLSOfNotDvd
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_cb.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeffSpecAlgebraMapOfNeg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.LocM.FJ.MultiRing
variable {K : Type} [Field K] {r : ℕ}
namespace GlobalTheory.LocM.FJ.MultiRing
theorem _root_.solution : Function.Injective (algebraMap (MvPowerSeries (Fin r) K) (MultiRing K r)) :=
  IsLocalization.injective _ powers_le
end GlobalTheory.LocM.FJ.MultiRing
