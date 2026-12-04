-- Prove2me | solution 1 for GlobalTheory.PhiRootVal.unitV_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:08.560207+00:00
-- url     : https://prove2.me/submissions/992002a5-d5dc-4e01-89dd-f87c3984e4f1

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Theorems.hex_31.hex_6d.Thm_GlobalTheory_PhiRootVal_RootOrZero_zero
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_PhiRootVal_hom_root
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.PhiRootVal
variable {K : Type} [Field K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.PhiRootVal
theorem _root_.solution (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a : E) : RootOrZero (LocE.unitV χ a) := by
  unfold LocE.unitV
  split_ifs with h
  · exact hom_root χ _
  · exact RootOrZero.zero
end GlobalTheory.PhiRootVal
