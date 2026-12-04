-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.key_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:38.573766+00:00
-- url     : https://prove2.me/submissions/2270c851-0b61-4035-a973-cba55a793a0b

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_a7.hex_1f.Thm_Formalism_L2_SG_Pf_X_le_orth_sat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_86.hex_15.Thm_P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_4a.hex_22.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_7b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_isom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {G₁ G₂ : LFlag S r T'} {m₁ m₂ β τ : S.V ≃ₗ[E] S.V}
    (hm₁ : m₁ ∈ NLam Λ G₁) (hm₂ : m₂ ∈ NLam Λ G₂)
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hβX : (Xsp G₁).map (β : S.V →ₗ[E] S.V) = Xsp G₂)
    (hτX : ∀ x ∈ Xsp G₁, τ x ∈ Xsp G₁) (hτ : ∀ x ∈ orth S (Xsp G₁), τ x - x ∈ Xsp G₁)
    {x : S.V} (hx : x ∈ orth S (Xsp G₁)) : m₂ (β (τ (m₁.symm x))) - β x ∈ Xsp G₂ := by
  have hmi := nlam_inv hm₁
  have h1 : m₁.symm x - x ∈ Xsp G₁ := hmi.2.2 x hx
  have h2 : τ (m₁.symm x) - x ∈ Xsp G₁ := by
    have : τ (m₁.symm x) - x = (τ x - x) + τ (m₁.symm x - x) := by rw [map_sub]; abel
    rw [this]; exact add_mem (hτ x hx) (hτX _ h1)
  have hβmem : ∀ y ∈ Xsp G₁, β y ∈ Xsp G₂ := fun y hy => hβX ▸ Submodule.mem_map_of_mem hy
  have h3 : β (τ (m₁.symm x)) - β x ∈ Xsp G₂ := by rw [← map_sub]; exact hβmem _ h2
  have h4 : β x ∈ orth S (Xsp G₂) := by
    rw [mem_orth'] at hx ⊢
    intro y hy
    rw [← hβX] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    show S.hT (β y0) (β x) = 0
    rw [Formalism.L2.SG.Saturated.isom_apply hβ]; exact hx y0 hy0
  have h5 : β (τ (m₁.symm x)) ∈ orth S (Xsp G₂) := by
    have : β (τ (m₁.symm x)) = β x + (β (τ (m₁.symm x)) - β x) := by abel
    rw [this]; exact add_mem h4 (X_le_orth_sat G₂ h3)
  have h6 := hm₂.2.2 _ h5
  have : m₂ (β (τ (m₁.symm x))) - β x =
      (m₂ (β (τ (m₁.symm x))) - β (τ (m₁.symm x))) + (β (τ (m₁.symm x)) - β x) := by abel
  rw [this]; exact add_mem h6 h3
end Formalism.L2.SG.Pf.FinXP
