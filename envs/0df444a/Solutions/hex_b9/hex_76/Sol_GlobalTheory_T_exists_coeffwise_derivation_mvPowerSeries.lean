-- Prove2me | solution 1 for GlobalTheory.T.exists_coeffwise_derivation_mvPowerSeries
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:28:39.035479+00:00
-- url     : https://prove2.me/submissions/d270822a-7910-4a99-81db-2556582d5986

import Mathlib
import Definitions.hex_81.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffwiseDerivationMvPowerSeries
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_56.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffwiseDerivationMvPowerSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (σ R : Type) [CommRing R] (D : Derivation ℤ R R), ∃ E : Derivation ℤ (MvPowerSeries σ R) (MvPowerSeries σ R), ∀ F α, MvPowerSeries.coeff α (E F) = D (MvPowerSeries.coeff α F) := by
  intro σ R _ D
  classical
  have hc : ∀ (f : (σ →₀ ℕ) → R) α, MvPowerSeries.coeff α (f : MvPowerSeries σ R) = f α := fun _ _ => rfl
  let L : MvPowerSeries σ R →ₗ[ℤ] MvPowerSeries σ R :=
    { toFun := fun F α => D (MvPowerSeries.coeff α F)
      map_add' := by
        intro F G; ext α
        change D (MvPowerSeries.coeff α (F + G)) = D (MvPowerSeries.coeff α F) + D (MvPowerSeries.coeff α G)
        rw [map_add, map_add]
      map_smul' := by
        intro z F; ext α
        change D (MvPowerSeries.coeff α (z • F)) = z • D (MvPowerSeries.coeff α F)
        rw [map_zsmul, map_zsmul] }
  refine ⟨Derivation.mk' L (fun F G => ?_), fun F α => rfl⟩
  ext α
  change D (MvPowerSeries.coeff α (F * G)) = MvPowerSeries.coeff α (F * L G + G * L F)
  rw [map_add, mul_comm G, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  change _ = MvPowerSeries.coeff p.1 F * D (MvPowerSeries.coeff p.2 G) + D (MvPowerSeries.coeff p.1 F) * MvPowerSeries.coeff p.2 G
  ring
