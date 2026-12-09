-- Prove2me | solution 1 for GlobalTheory.HypPair.linOm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:38:14.756108+00:00
-- url     : https://prove2.me/submissions/979c70d7-c1e0-4b19-9e86-96764497dabd

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_FockCxAlg_actC_actC
import Theorems.hex_a1.hex_ee.Thm_GlobalTheory_FockCxAlg_actC_one
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Invertible (2 : k)]
  {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E} {δ : E} {ψ : AddChar k ℂ}
omit [Invertible (2 : k)]
namespace GlobalTheory.HypPair
theorem _root_.solution (e : (Fin 2 → E) ≃ₗ[k] (Fin 4 → k)) (J : Matrix (Fin 2) (Fin 2) E) (h : UG c J)
    {φ : (Fin 4 → k) → ℂ} (hφ : φ ∈ SB (Fin 4 → k)) : linOm e J h φ ∈ SB (Fin 4 → k) := by
  let a : (Fin 4 → k) ≃ₜ (Fin 4 → k) :=
    { toFun := actC e (h : GL (Fin 2) E)⁻¹
      invFun := actC e (h : GL (Fin 2) E)
      left_inv := fun x => by rw [actC_actC, mul_inv_cancel, actC_one]
      right_inv := fun x => by rw [actC_actC, inv_mul_cancel, actC_one]
      continuous_toFun := LinearMap.continuous_on_pi _
      continuous_invFun := LinearMap.continuous_on_pi _ }
  exact ⟨hφ.1.comp_continuous a.continuous, hφ.2.comp_homeomorph a⟩
end GlobalTheory.HypPair
