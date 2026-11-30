-- Prove2me | solution 1 for GlobalTheory.GaugeEx.StepTr.frame_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:24:00.395731+00:00
-- url     : https://prove2.me/submissions/2903b317-a6be-454b-80c5-f26065d1aa8b

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_08.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasisStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOneVectorStepCompatibleChangeOfBasis
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.StepTr
namespace GlobalTheory.GaugeEx.StepTr
theorem _root_.solution {S : Type} [CommRing S] {n m : ℕ} {g g₂ P : Matrix (Fin n) (Fin n) S}
    {k k₂ : Matrix (Fin m) (Fin m) S} {Q : GL (Fin m) S} {B B₂ : Matrix (Fin n) (Fin m) S}
    (hB : P * B₂ = B * Q.val) (h1 : g * P = P * g₂) (h2 : g₂ * B₂ = B₂ * k₂)
    (h3 : k * Q.val = Q.val * k₂) : g * B = B * k := by
  have key : g * B * Q.val = B * k * Q.val := by
    calc g * B * Q.val = g * (B * Q.val) := Matrix.mul_assoc _ _ _
      _ = (g * P) * B₂ := by rw [← hB, Matrix.mul_assoc]
      _ = P * (g₂ * B₂) := by rw [h1, Matrix.mul_assoc]
      _ = (P * B₂) * k₂ := by rw [h2, Matrix.mul_assoc]
      _ = B * (Q.val * k₂) := by rw [hB, Matrix.mul_assoc]
      _ = B * k * Q.val := by rw [← h3, Matrix.mul_assoc]
  calc g * B = g * B * Q.val * (Q⁻¹).val := by rw [Matrix.mul_assoc (g * B), Units.mul_inv, Matrix.mul_one]
    _ = B * k * Q.val * (Q⁻¹).val := by rw [key]
    _ = B * k := by rw [Matrix.mul_assoc (B * k), Units.mul_inv, Matrix.mul_one]
end GlobalTheory.GaugeEx.StepTr
