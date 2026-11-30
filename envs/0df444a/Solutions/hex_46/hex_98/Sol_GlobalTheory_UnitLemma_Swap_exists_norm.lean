-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:49:38.205053+00:00
-- url     : https://prove2.me/submissions/180b338d-93cb-4655-bc81-d97829d9c1af

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (B : InvAlg K) {e : B.A} (hi : e * e = e) (hs : e + B.σ e = 1) (x : B.A) (hx : IsUnit x)
    (hf : B.σ x = x) : ∃ u : B.Aˣ, x = 1 * (u * B.σ (u : B.A)) := by
  obtain ⟨v, rfl⟩ := hx
  have hse : B.σ e = 1 - e := by rw [← hs]; ring
  have hvw : (v : B.A) * ((v⁻¹ : B.Aˣ) : B.A) = 1 := Units.mul_inv v

  have hu : (e * v + (1 - e)) * (e * ((v⁻¹ : B.Aˣ) : B.A) + (1 - e)) = 1 := by
    linear_combination ((v : B.A) * ((v⁻¹ : B.Aˣ) : B.A) - v - ((v⁻¹ : B.Aˣ) : B.A) + 1) * hi + e * hvw
  refine ⟨Units.mkOfMulEqOne _ _ hu, ?_⟩
  rw [Units.val_mkOfMulEqOne, map_add, map_mul, map_sub, map_one, hf, hse]
  linear_combination ((v : B.A) ^ 2 - 2 * v + 1) * hi
end GlobalTheory.UnitLemma.Swap
