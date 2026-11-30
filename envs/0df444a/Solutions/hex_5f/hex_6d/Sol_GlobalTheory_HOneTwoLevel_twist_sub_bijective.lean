-- Prove2me | solution 1 for GlobalTheory.HOneTwoLevel.twist_sub_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:31.640225+00:00
-- url     : https://prove2.me/submissions/3587a52f-0176-4749-ad72-862683787348

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixedStatement
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish
import Definitions.hex_2b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDuality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HOneTwoLevel
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.HOneTwoLevel
theorem _root_.solution {k : Type} [Field k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (c : k) (hc : c ≠ 0)
    (hne : ¬ A.charpoly.IsRoot c) :
    Function.Bijective (fun v : Fin n → k => c⁻¹ • Matrix.toLin' A v - v) := by
  let f : (Fin n → k) →ₗ[k] (Fin n → k) := c⁻¹ • Matrix.toLin' A - LinearMap.id
  have hf : ∀ v, f v = c⁻¹ • Matrix.toLin' A v - v := fun v => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, hf, sub_eq_zero] at hv
    rw [Submodule.mem_bot]
    by_contra h0
    apply hne
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    have hAv : Matrix.toLin' A v = c • v := by
      calc Matrix.toLin' A v = c • (c⁻¹ • Matrix.toLin' A v) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        _ = c • v := by rw [hv]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 hAv, h0⟩
  have hbij : Function.Bijective f := ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  exact hbij
end GlobalTheory.HOneTwoLevel
