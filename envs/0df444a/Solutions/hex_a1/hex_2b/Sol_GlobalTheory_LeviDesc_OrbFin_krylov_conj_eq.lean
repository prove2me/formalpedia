-- Prove2me | solution 1 for GlobalTheory.LeviDesc.OrbFin.krylov_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:27:36.460488+00:00
-- url     : https://prove2.me/submissions/c2eb62af-e5b5-44e0-ae70-8a2e5f08d320

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_0e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerBlockLeParabolic
import Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitDetKrylovMatrixOfSeparableStatement
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovMatrixConjEqOfCharpolyEqStatement
import Definitions.hex_83.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactInvertibleKrylovMatricesStatement
import Definitions.hex_70.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParabolicDoubleCosetsOrbitalIntegral
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_03.hex_85.Thm_GlobalTheory_T_krylovMatrix_conj_eq_of_charpoly_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.OrbFin
open GlobalTheory.LeviDesc.Krylov
namespace GlobalTheory.LeviDesc.OrbFin
theorem _root_.solution {F : Type} [Field F] {r : ℕ} (y y' : Matrix (Fin r) (Fin r) F) (e e' : Fin r → F)
    (hc : y.charpoly = y'.charpoly) (he : IsUnit (krylov y e).det) (he' : IsUnit (krylov y' e').det) :
    (krylov y e)⁻¹ * y * krylov y e = (krylov y' e')⁻¹ * y' * krylov y' e' :=
  GlobalTheory.T.krylovMatrix_conj_eq_of_charpoly_eq y y' e e' hc he he'
end GlobalTheory.LeviDesc.OrbFin
