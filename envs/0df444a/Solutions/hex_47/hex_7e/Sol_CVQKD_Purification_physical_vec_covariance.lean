-- Prove2me | solution 1 for CVQKD.Purification.physical_vec_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:09.06701+00:00
-- url     : https://prove2.me/submissions/10bf8f99-14f9-4c4f-a19d-8b1901a51ad9

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_32.hex_1c.Thm_CVQKD_Purification_passiveAction_regroup
import Theorems.hex_75.hex_b0.Thm_CVQKD_Purification_physicalPairKet_regroup
import Theorems.hex_63.hex_d8.Thm_CVQKD_Purification_secondQuantization_block_kets
import Theorems.hex_aa.hex_54.Thm_CVQKD_Purification_secondQuantization_conjugate_ket
import Theorems.hex_8e.hex_0b.Thm_CVQKD_Purification_secondQuantization_cutoff_ket
import Theorems.hex_9a.hex_c0.Thm_CVQKD_Purification_vec_covariance

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct Kronecker
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix

private theorem physicalPairKet_action (n K : ℕ) (U : ModeUnitary n)
    (cd : ABIndex n K × ABIndex n K) :
    passiveAction n U (physicalPairKet n K cd) =
      ∑ ab : ABIndex n K × ABIndex n K,
        (abCutoffRepresentation n K U ab.1 cd.1 * conj (abCutoffRepresentation n K U ab.2 cd.2)) •
          physicalPairKet n K ab := by
  have hcopy (a b : ABIndex n K) :
      cutoffUnitary (ABModes n) K (Matrix.UnitaryGroup.map_star (abUnitary n U)) a b =
        conj (abCutoffRepresentation n K U a b) := by
    change cutoffUnitary (ABModes n) K (Matrix.UnitaryGroup.map_star (abUnitary n U)) a b =
      conj (cutoffUnitary (ABModes n) K (abUnitary n U) a b)
    simpa only [cutoffUnitary_apply] using
      secondQuantization_conjugate_ket (abUnitary n U) a.val b.val
  apply (modeRename (regroupABCopy n)).injective
  rcases cd with ⟨c,d⟩
  rw [passiveAction_regroup, physicalPairKet_regroup, secondQuantization_block_kets,
    secondQuantization_cutoff_ket (ABModes n) K _ c,
    secondQuantization_cutoff_ket (ABModes n) K _ d]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, Fintype.sum_prod_type, physicalPairKet_regroup, hcopy]
  rw [Finset.sum_comm]
  rfl

private theorem physicalEmbed_passive_mulVec (n K : ℕ) (U : ModeUnitary n)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    passiveAction n U (physicalEmbed n K x) = physicalEmbed n K
      (WithLp.toLp 2 (((abCutoffRepresentation n K U).val ⊗ₖ
        (abCutoffRepresentation n K U).val.map (starRingEnd ℂ)) *ᵥ x)) := by
  rw [physicalEmbed_eq_sum, physicalEmbed_eq_sum]
  simp only [map_sum, map_smul, physicalPairKet_action, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab _
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro cd _
  congr 1
  ring
end CVQKD.Purification
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct Kronecker
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix

theorem solution (n K : ℕ) (U : ModeUnitary n)
    (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    passiveAction n U (physicalEmbed n K (CVQKD.Purification.vec C)) =
      physicalEmbed n K (CVQKD.Purification.vec ((abCutoffRepresentation n K U).val * C *
        (abCutoffRepresentation n K U).valᴴ)) := by
  rw [physicalEmbed_passive_mulVec, vec_covariance]
