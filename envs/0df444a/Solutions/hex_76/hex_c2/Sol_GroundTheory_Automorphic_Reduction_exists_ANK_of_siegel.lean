-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_ANK_of_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:28:16.343698+00:00
-- url     : https://prove2.me/submissions/86158286-11f0-4433-8c24-054abe3d909b

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Theorems.hex_58.hex_96.Thm_GroundTheory_Automorphic_Reduction_apply_self_ne_zero_of_isUpperTriangular
import Theorems.hex_10.hex_5d.Thm_GroundTheory_Automorphic_Reduction_unipotentOfCoords_unipotentPart_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {n : ℕ}
variable [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {b : GL (Fin n) 𝕜} (hb : (b : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular)
    (r : PosDiag (Fin n)) (k₀ : unitaryGroup (Fin n) 𝕜) :
    ∃ (a : diagPosSubgroup (Fin n) 𝕜) (u : upperUnipotentSubgroup (Fin n) 𝕜)
      (k : unitaryGroup (Fin n) 𝕜),
      b * diagPosOf r * Unitary.toUnits k₀ =
        (a : GL (Fin n) 𝕜) * (u : GL (Fin n) 𝕜) * Unitary.toUnits k ∧
      (∀ i, ((a : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i i =
        ((‖(b : Matrix (Fin n) (Fin n) 𝕜) i i‖ * r.1 i : ℝ) : 𝕜)) ∧
      diagConj a u = unipotentCoordsHomeomorph (unipotentPart (b : Matrix (Fin n) (Fin n) 𝕜)) := by
  have hb0 := apply_self_ne_zero_of_isUpperTriangular hb
  set ar : PosDiag (Fin n) := ⟨fun i => ‖(b : Matrix (Fin n) (Fin n) 𝕜) i i‖ * r.1 i,
    fun i => mul_pos (norm_pos_iff.2 (hb0 i)) (r.2 i)⟩ with har
  set a : diagPosSubgroup (Fin n) 𝕜 := diagPosHomeomorph ar with ha
  set nU : upperUnipotentSubgroup (Fin n) 𝕜 :=
    unipotentCoordsHomeomorph (unipotentPart (b : Matrix (Fin n) (Fin n) 𝕜)) with hnU
  set φ := phaseUnitary (fun i => (b : Matrix (Fin n) (Fin n) 𝕜) i i) hb0 with hφ
  refine ⟨a, diagConj a⁻¹ nU, φ * k₀, ?_, fun i => ?_, ?_⟩
  · have hkey : b * diagPosOf r =
        (nU : GL (Fin n) 𝕜) * (a : GL (Fin n) 𝕜) * Unitary.toUnits φ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mul, hnU, coe_unipotentCoordsHomeomorph, ha,
        coe_diagPosHomeomorph, coe_diagPosOf, coe_diagPosOf, Unitary.val_toUnits_apply,
        show ((φ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
          diagonal fun i => (b : Matrix (Fin n) (Fin n) 𝕜) i i /
            (‖(b : Matrix (Fin n) (Fin n) 𝕜) i i‖ : 𝕜) from rfl]
      conv_lhs => rw [← unipotentOfCoords_unipotentPart_mul hb]
      rw [mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2
      funext i
      have h0 : (‖(b : Matrix (Fin n) (Fin n) 𝕜) i i‖ : 𝕜) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.2 (hb0 i)).ne'
      rw [har]
      push_cast
      field_simp
    rw [hkey, map_mul]
    change (nU : GL (Fin n) 𝕜) * (a : GL (Fin n) 𝕜) * Unitary.toUnits φ * Unitary.toUnits k₀ =
      (a : GL (Fin n) 𝕜) * ((a : GL (Fin n) 𝕜)⁻¹ * (nU : GL (Fin n) 𝕜) * (a : GL (Fin n) 𝕜)⁻¹⁻¹) *
        (Unitary.toUnits φ * Unitary.toUnits k₀)
    group
  · rw [ha, coe_diagPosHomeomorph, coe_diagPosOf, diagonal_apply_eq]
  · apply Subtype.ext
    rw [coe_diagConj, coe_diagConj]
    simp only [Subgroup.coe_inv]
    group
end GroundTheory.Automorphic.Reduction
