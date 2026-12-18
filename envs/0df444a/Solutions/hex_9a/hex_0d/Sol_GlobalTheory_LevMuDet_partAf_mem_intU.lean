-- Prove2me | solution 1 for GlobalTheory.LevMuDet.partAf_mem_intU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:54:24.066584+00:00
-- url     : https://prove2.me/submissions/73fa89b5-ea06-4df2-8449-35c9f86c8fe6

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_0c.hex_cf.Thm_GlobalTheory_LevMuDet_component_mulIndicator_of_mem
import Theorems.hex_d1.hex_a9.Thm_GlobalTheory_LevMuDet_component_mulIndicator_of_notMem
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_9e.hex_cc.Thm_GlobalTheory_Mem_ReadEx_mem_intU_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LevMuDet
theorem _root_.solution {y : (AfE F E)ˣ} (hy : y ∈ intU F E) (S : Finset (HeightOneSpectrum (𝓞 E))) : partAf F y S ∈ intU F E := by
  refine (mem_intU_iff _).2 fun P => ?_
  change Valued.v (evP F P (partAf F y S : AfE F E)) = 1
  by_cases h : P ∈ S
  · rw [component_mulIndicator_of_mem y h]
    exact (mem_intU_iff _).1 hy P
  · rw [component_mulIndicator_of_notMem y h, map_one]
end GlobalTheory.LevMuDet
