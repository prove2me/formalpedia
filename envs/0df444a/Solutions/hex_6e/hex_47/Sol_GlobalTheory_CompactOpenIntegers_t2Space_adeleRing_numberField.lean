-- Prove2me | solution 1 for GlobalTheory.CompactOpenIntegers.t2Space_adeleRing_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:57:58.274472+00:00
-- url     : https://prove2.me/submissions/d8799027-ee2e-450d-9bf2-60706074f7ba

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_51.hex_ff.Thm_GlobalTheory_CompactOpenIntegers_cont_eval
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompactOpenIntegers
theorem _root_.solution : T2Space (AdeleRing (𝓞 F) F) := by
  have h1 : T2Space (InfiniteAdeleRing F) := (inferInstance : T2Space ((v : InfinitePlace F) → v.Completion))
  have h2 : T2Space (FiniteAdeleRing (𝓞 F) F) :=
    T2Space.of_injective_continuous (f := fun (a : FiniteAdeleRing (𝓞 F) F) v => a v)
      (fun a b h => DFunLike.coe_injective h) (continuous_pi (cont_eval F))
  exact (inferInstance : T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
end GlobalTheory.CompactOpenIntegers
