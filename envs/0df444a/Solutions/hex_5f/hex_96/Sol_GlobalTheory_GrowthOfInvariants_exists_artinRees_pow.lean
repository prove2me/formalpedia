-- Prove2me | solution 1 for GlobalTheory.GrowthOfInvariants.exists_artinRees_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:55:42.199549+00:00
-- url     : https://prove2.me/submissions/54fcdd9e-1f66-49e5-930c-f447001e4b9c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTail
import Definitions.hex_c3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetFixedMemInvariants
import Definitions.hex_c6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.GrowthOfInvariants
open Pointwise
namespace GlobalTheory.GrowthOfInvariants
theorem _root_.solution {O M P : Type} [CommRing O] [IsNoetherianRing O] [AddCommGroup M]
    [Module O M] [AddCommGroup P] [Module O P] [Module.Finite O P] (φ : M →ₗ[O] P) (a : O) :
    ∃ c : ℕ, ∀ r, c ≤ r → ∀ x : M, φ x ∈ a ^ r • (⊤ : Submodule O P) →
      ∃ y : M, φ (x - a ^ (r - c) • y) = 0 := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {a}) (LinearMap.range φ)
  refine ⟨c, fun r hr x hx => ?_⟩
  have h1 : φ x ∈ Ideal.span {a} ^ r • (⊤ : Submodule O P) ⊓ LinearMap.range φ := by
    refine ⟨?_, LinearMap.mem_range_self φ x⟩
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]; exact hx
  rw [hc r hr] at h1
  have h2 : φ x ∈ a ^ (r - c) • LinearMap.range φ := by
    rw [← Submodule.ideal_span_singleton_smul, ← Ideal.span_singleton_pow]
    exact Submodule.smul_mono le_rfl inf_le_right h1
  obtain ⟨z, ⟨y, rfl⟩, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h2
  exact ⟨y, by rw [map_sub, map_smul, hz, sub_self]⟩
end GlobalTheory.GrowthOfInvariants
