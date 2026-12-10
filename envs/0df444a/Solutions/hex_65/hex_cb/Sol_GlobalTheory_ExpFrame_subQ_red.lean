-- Prove2me | solution 1 for GlobalTheory.ExpFrame.subQ_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:22.034379+00:00
-- url     : https://prove2.me/submissions/c99923d6-22fa-49f9-b284-cf36a4ce64e1

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg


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
open GlobalTheory GlobalTheory.ExpFrame
open Formalism.CohomologicalDescent.DepthNonnegative
variable (O : Type) [CommRing O] (N : ℕ) {ι : Type} [DecidableEq ι] (lam : ι → ℕ → ℕ) (ϖ : O)
attribute [local instance] GlobalTheory.ExpFrame.algRing
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.ExpFrame
theorem _root_.solution : SubQ O N lam ϖ (NablaT O N lam ⧸ redKer O N lam ϖ) := by
  refine ⟨⊤, (redKer O N lam ϖ).mkQ ∘ₗ (⊤ : Submodule (alg O N lam) (NablaT O N lam)).subtype, fun z => ?_, fun x y h => ?_⟩
  · obtain ⟨x, rfl⟩ := (redKer O N lam ϖ).mkQ_surjective z
    exact ⟨⟨x, trivial⟩, rfl⟩
  · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show (x : NablaT O N lam) ∈ (Ideal.span {ϖ} • ⊤ : Submodule O (NablaT O N lam))
    rw [h]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) trivial
end GlobalTheory.ExpFrame
