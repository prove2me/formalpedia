-- Prove2me | solution 1 for GlobalTheory.FinalJoin.CondTest.fieldOK_of_stages
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:21:30.246683+00:00
-- url     : https://prove2.me/submissions/4eee4d88-23a6-4cb4-8500-de92e5bf7cdd

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_14.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatLargeCoeff
import Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealProperties
import Definitions.hex_de.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesRingOfIntegersFull
import Definitions.hex_6e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesHasRootOfUnity
import Definitions.hex_d5.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntegralOfMemIntAE
import Theorems.hex_70.hex_58.Thm_GlobalTheory_LevelFibre_level_split
import Theorems.hex_81.hex_ca.Thm_GlobalTheory_Mem_Pre_level_split
import Theorems.hex_b3.hex_43.Thm_GlobalTheory_Mem_hermitianCodeWordStages_has_rootOfUnity
import Theorems.hex_82.hex_c0.Thm_GlobalTheory_Mem_hermitianCodeWordStages_ringOfIntegers_full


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
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.CondTest
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.FinalJoin.CondTest
theorem _root_.solution (X : GlobalTheory.Mem.Stages) {p : ℕ} (hp : p = X.toD7.host.pde ∨ p = X.toD7.host.pde')
    (hz : zeta p ∈ FO X.toD7)
    (hc : GlobalTheory.CompRat.CurveOver (hostOfRecord X.toD7) (FO X.toD7) (X.toD7.host.g 0 * X.toD7.host.g 1 * p))
    (hk : OKPsi X.toD7) (hv : VolTieG X.toD7) (h0 : 0 ∉ X.toD7.host.levelPrimes) : FieldOK X.toD7 p where
  own := hp
  full := GlobalTheory.Mem.hermitianCodeWordStages_ringOfIntegers_full X
  zetaM := GlobalTheory.Mem.hermitianCodeWordStages_has_rootOfUnity X
  zetaP := hz
  curve := hc
  kpsi := hk
  vol := hv
  bad := h0
  split := by
    rcases hp with rfl | rfl
    · exact X.B.level_split _ X.B.host.pde_level.1
    · exact X.B.level_split _ X.B.host.pde_level.2
end GlobalTheory.FinalJoin.CondTest
