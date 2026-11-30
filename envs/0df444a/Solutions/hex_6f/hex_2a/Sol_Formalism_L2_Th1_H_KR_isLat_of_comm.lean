-- Prove2me | solution 1 for Formalism.L2.Th1.H.KR.isLat_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:30:19.287071+00:00
-- url     : https://prove2.me/submissions/a353e6e4-ae99-4096-9689-cd304155b642

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
import Definitions.hex_ba.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GaussSumEighthPower
import Definitions.hex_66.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_UnitaryEighthOf
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Theorems.hex_3d.hex_dd.Thm_Formalism_L2_Th1_H_isLat_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.KR
namespace Formalism.L2.Th1.H.KR
theorem _root_.solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {Λ Λ₁ : AddSubgroup V}
    (hL : IsLat Λ) (h1 : Λ₁.relIndex Λ ≠ 0) (h2 : Λ.relIndex Λ₁ ≠ 0) : IsLat Λ₁ := by
  constructor
  · have := hL.1
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Λ.relIndex Λ₁).factorial := ⟨_, rfl⟩
    have hN0 : N ≠ 0 := by rw [hN]; exact Nat.factorial_ne_zero _
    have hmem : ∀ x : Λ₁, N • (x : V) ∈ Λ := fun x =>
      (AddSubgroup.nsmul_mem_of_relIndex_ne_zero_of_dvd h2 x.2
        (fun k hk hk' => by rw [hN]; exact Nat.dvd_factorial hk hk')).1
    let f : Λ₁ → Λ := fun x => ⟨N • (x : V), hmem x⟩
    have hf : Continuous f := Continuous.subtype_mk (continuous_subtype_val.const_smul N) _
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have h3 : N • (x : V) = N • (y : V) := congrArg Subtype.val hxy
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h3
      exact smul_right_injective V (by exact_mod_cast hN0 : (N : ℝ) ≠ 0) h3
    exact DiscreteTopology.of_continuous_injective hf hinj
  · have h3 := (isLat_inf hL h1).2
    rw [eq_top_iff, ← h3]
    exact Submodule.span_mono fun x hx => hx.2
end Formalism.L2.Th1.H.KR
