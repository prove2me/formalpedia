-- Prove2me | solution 1 for GlobalTheory.HCChar.isGlobalChar_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:21.897478+00:00
-- url     : https://prove2.me/submissions/fd92aad8-c524-4fab-8369-01aeb0d55c27

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_77.hex_96.Thm_GlobalTheory_HCChar_isInducing_matCoord
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_OpTrace_repTrace_charRep
import Theorems.hex_ee.hex_78.Thm_GlobalTheory_Orb_continuous_of_mem_ccSmooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
namespace GlobalTheory.HCChar
theorem _root_.solution (μ : Measure (UJ ε)) [μ.IsHaarMeasure] : IsGlobalChar μ (charRep 1) fun _ => 1 :=
  ⟨⟨continuous_const.locallyIntegrable, fun _ _ => continuousAt_const, fun _ hf =>
    repTrace_charRep (χ := 1) continuous_const (continuous_of_mem_ccSmooth isInducing_matCoord.continuous hf) hf.1⟩,
    fun _ _ => ⟨⟨fun _ => 1, analyticAt_const, .of_forall fun _ => rfl⟩, fun _ => rfl⟩⟩
end GlobalTheory.HCChar
