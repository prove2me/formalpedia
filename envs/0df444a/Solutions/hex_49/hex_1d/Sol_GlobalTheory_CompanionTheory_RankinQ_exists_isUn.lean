-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinQ.exists_isUn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:13.382571+00:00
-- url     : https://prove2.me/submissions/01a62393-7744-4527-b92f-e20268f39f5e

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Theorems.hex_86.hex_0a.Thm_GlobalTheory_CompanionTheory_RankinQ_finAt_ofFinSupp
import Theorems.hex_21.hex_51.Thm_GlobalTheory_CompanionTheory_RankinQ_infAt_ofFinSupp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinQ
namespace GlobalTheory.CompanionTheory.RankinQ
theorem _root_.solution (S : Finset Pl) (x : ∀ v : S, Qv v.1) : ∃ h, IsUn S x h := by
  let f : ∀ u : Pl, GL (Fin 2) (Qv u) := fun u => if e : u ∈ S then uni2 (x ⟨u, e⟩) else 1
  have hf : ∀ u ∉ S, f u = 1 := fun u hu => dif_neg hu
  refine ⟨ofFinSupp S f hf, fun v => ?_, fun u hu => ?_, fun w => infAt_ofFinSupp _ _ _ w⟩
  · rw [finAt_ofFinSupp]
    exact dif_pos v.2
  · rw [finAt_ofFinSupp]
    exact hf u hu
end GlobalTheory.CompanionTheory.RankinQ
