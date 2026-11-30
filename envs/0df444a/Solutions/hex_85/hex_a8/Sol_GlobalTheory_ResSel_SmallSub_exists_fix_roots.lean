-- Prove2me | solution 1 for GlobalTheory.ResSel.SmallSub.exists_fix_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:50:59.262436+00:00
-- url     : https://prove2.me/submissions/67d1fb19-2801-4979-847c-60438b1c5e10

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SmallSub
namespace GlobalTheory.ResSel.SmallSub
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {n : ℕ}
    (hn : n ≠ 0) : ∃ K : Subgroup (G F Ω), IsOpen (K : Set (G F Ω)) ∧ (∀ a b : G F Ω, a * b * a⁻¹ * b⁻¹ ∈ K) ∧
      ∀ g ∈ K, ∀ ζ : Ω, ζ ^ n = 1 → g ζ = ζ := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero n := ⟨hn⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  have hp : ∀ ζ : Ω, ζ ^ n = 1 → ∃ k : ℕ, ξ ^ k = ζ := fun ζ h => by
    obtain ⟨k, -, hk⟩ := hξ.eq_pow_of_pow_eq_one h
    exact ⟨k, hk⟩
  have hc : ∀ a b : G F Ω, a (b ξ) = b (a ξ) := fun a b => by
    obtain ⟨j, hj⟩ := hp (a ξ) (by rw [← map_pow, hξ.pow_eq_one, map_one])
    obtain ⟨k, hk⟩ := hp (b ξ) (by rw [← map_pow, hξ.pow_eq_one, map_one])
    conv_lhs => rw [← hk, map_pow, ← hj]
    conv_rhs => rw [← hj, map_pow, ← hk]
    rw [← pow_mul, ← pow_mul, mul_comm]
  refine ⟨MulAction.stabilizer (G F Ω) ξ, stabilizer_isOpen_of_isIntegral ξ, fun a b => ?_, fun g hg ζ h => ?_⟩
  · show a (b (a⁻¹ (b⁻¹ ξ))) = ξ
    rw [hc a⁻¹ b⁻¹, mul_inv_apply, mul_inv_apply]
  · obtain ⟨k, rfl⟩ := hp ζ h
    have : g ξ = ξ := hg
    rw [map_pow, this]
end GlobalTheory.ResSel.SmallSub
