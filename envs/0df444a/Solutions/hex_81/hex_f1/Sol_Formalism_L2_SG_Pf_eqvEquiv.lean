-- Prove2me | solution 1 for Formalism.L2.SG.Pf.eqvEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:20:02.373495+00:00
-- url     : https://prove2.me/submissions/5b0380cd-e9ce-43ac-9d4b-219e523580b4

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Theorems.hex_b5.hex_c3.Thm_P2M_Formalism_L2_SG_Pf_gmap_mul__02082d610126
import Theorems.hex_c0.hex_d8.Thm_P2M_Formalism_L2_SG_Pf_gmap_one__ed0c758a33c9
import Theorems.hex_ff.hex_bf.Thm_Formalism_L2_SG_Pf_kmap_mul
import Theorems.hex_13.hex_17.Thm_Formalism_L2_SG_Pf_kmap_one
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_04.hex_7c.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_one__53f5c1665cca
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : EqvEquiv X u := by
  have st_one : (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ stabF D (X.Fu u) :=
    ⟨one_mem _, fun j => kmap_one _, rfl⟩
  have st_mul : ∀ γ ∈ stabF D (X.Fu u), ∀ δ ∈ stabF D (X.Fu u), γ * δ ∈ stabF D (X.Fu u) := by
    intro γ hγ δ hδ
    refine ⟨mul_mem hγ.1 hδ.1, fun j => ?_, ?_⟩
    · rw [kmap_mul, hδ.2.1 j, hγ.2.1 j]
    · show γ (δ (X.Fu u).z) = (X.Fu u).z
      rw [hδ.2.2, hγ.2.2]
  have st_inv : ∀ γ ∈ stabF D (X.Fu u), γ⁻¹ ∈ stabF D (X.Fu u) := by
    intro γ hγ
    refine ⟨inv_mem hγ.1, fun j => ?_, ?_⟩
    · conv_lhs => rw [← hγ.2.1 j]
      rw [← kmap_mul, inv_mul_cancel, kmap_one]
    · show γ.symm (X.Fu u).z = (X.Fu u).z
      conv_lhs => rw [← hγ.2.2]
      exact γ.symm_apply_apply _
  refine ⟨fun Λ => ⟨1, st_one, gmap_one' Λ⟩, fun h => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := h
    exact ⟨γ⁻¹, st_inv γ hγ, by rw [← gmap_mul', inv_mul_cancel, gmap_one']⟩
  · obtain ⟨γ, hγ, rfl⟩ := h1
    obtain ⟨δ, hδ, rfl⟩ := h2
    exact ⟨δ * γ, st_mul δ hδ γ hγ, gmap_mul' δ γ _⟩
end Formalism.L2.SG.Pf
