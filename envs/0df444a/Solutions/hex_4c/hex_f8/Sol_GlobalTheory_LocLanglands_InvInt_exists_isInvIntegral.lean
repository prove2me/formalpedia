-- Prove2me | solution 1 for GlobalTheory.LocLanglands.InvInt.exists_isInvIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:47:13.003983+00:00
-- url     : https://prove2.me/submissions/8535ed79-7f52-4adc-ba12-e4aefb040b45

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_ec.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientInvariantMeasureExistsUniqueUnimodular
import Definitions.hex_8f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarIsMulRightInvariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_LocLanglands_InvInt_exists_invariant_form
import Theorems.hex_04.hex_95.Thm_GlobalTheory_LocLanglands_InvInt_isClosed_unipB
import Theorems.hex_fb.hex_7e.Thm_GlobalTheory_LocLanglands_InvInt_isTestFun_indicator
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_59.hex_94.Thm_GlobalTheory_SmGL_UnipHaar_haar_isMulRightInvariant
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped Pointwise
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.InvInt
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace GlobalTheory.LocLanglands.InvInt
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (m : ℕ) :
    ∃ (I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ) (f : GL (Fin m) k → ℂ), IsInvIntegral I ∧ IsTestFun f ∧ I f ≠ 0 := by
  borelize k
  obtain ⟨I, h1, h2⟩ := exists_invariant_form (H := unipB k (Fin m)) isClosed_unipB
    (fun μ _ => inferInstance)
    (fun μ hμ => @UnipHaar.haar_isMulRightInvariant k _ _ _ _ (Fin m) (Fin m) (fun _ => Unit) _ _ _ _ _ _
      (points (Fin m)) (inferInstance : MeasurableSpace (unipB k (Fin m)))
      (inferInstance : BorelSpace (unipB k (Fin m))) μ hμ)
    (KO k (Fin m)) isOpen_KO isCompact_KO
  exact ⟨I, _, fun f hf => h1 f hf.1 hf.2.1.continuous hf.2.2, isTestFun_indicator, h2⟩
end GlobalTheory.LocLanglands.InvInt
