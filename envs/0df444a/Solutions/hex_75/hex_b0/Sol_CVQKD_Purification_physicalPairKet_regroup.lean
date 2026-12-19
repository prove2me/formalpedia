-- Prove2me | solution 1 for CVQKD.Purification.physicalPairKet_regroup
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:48.151483+00:00
-- url     : https://prove2.me/submissions/b5031057-5422-46d0-8507-a37d233d3c11

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_03.hex_22.Thm_CVQKD_Fock_modeUnionTensorIsometry_ket

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

theorem solution (n K : ℕ) (a b : ABIndex n K) :
    modeRename (regroupABCopy n) (physicalPairKet n K (a,b)) =
      modeUnionTensorIsometry (occupationKet a.val ⊗ₜ[ℂ] occupationKet b.val) := by
  rw [physicalPairKet, modeRename_ket, modeUnionTensorIsometry_ket]
  congr 1
  exact (Finsupp.equivCongrLeft (regroupABCopy n)).apply_symm_apply _
