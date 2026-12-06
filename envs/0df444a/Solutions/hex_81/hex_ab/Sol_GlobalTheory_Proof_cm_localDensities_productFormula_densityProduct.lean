-- Prove2me | solution 1 for GlobalTheory.Proof.cm_localDensities_productFormula.densityProduct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:48:59.969396+00:00
-- url     : https://prove2.me/submissions/eb699e88-f879-4eb8-8ae7-74a316582569

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndexStatement
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscrStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEqStandardAdeleCharRationalDilateStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInvStatement
import Definitions.hex_65.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacterStatement
import Definitions.hex_47.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmLocalDensitiesProductFormula
import Theorems.hex_eb.hex_32.Thm_GlobalTheory_T_dual_lattice_different_index
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_T_existsUnique_isStandardAdeleChar_unramifiedCM_base
import Theorems.hex_2f.hex_07.Thm_GlobalTheory_T_exists_eq_standardAdeleChar_rational_dilate
import Theorems.hex_27.hex_79.Thm_GlobalTheory_T_finprod_localDifferentIdealNorm_eq_discr
import Theorems.hex_27.hex_bc.Thm_GlobalTheory_T_hasProd_quadExtLocalEulerFactorInv_inv
import Theorems.hex_06.hex_05.Thm_GlobalTheory_T_product_localDensities_adeleCharacter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.cm_localDensities_productFormula
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.DensityProduct := by
  exact fun F E _ _ _ _ _ _ σ h₁ h₂ h₃ =>
    ⟨GlobalTheory.T.existsUnique_isStandardAdeleChar_unramifiedCM_base F E σ h₁ h₂ h₃, GlobalTheory.T.dual_lattice_different_index F E σ h₁ h₂ h₃, GlobalTheory.T.finprod_localDifferentIdealNorm_eq_discr F E σ h₁ h₂ h₃,
      GlobalTheory.T.exists_eq_standardAdeleChar_rational_dilate F E σ h₁ h₂ h₃, GlobalTheory.T.hasProd_quadExtLocalEulerFactorInv_inv F E σ h₁ h₂ h₃, GlobalTheory.T.product_localDensities_adeleCharacter F E σ h₁ h₂ h₃⟩
