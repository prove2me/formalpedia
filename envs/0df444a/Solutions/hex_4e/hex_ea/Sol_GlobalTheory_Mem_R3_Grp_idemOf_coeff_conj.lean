-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Grp.idemOf_coeff_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:55:40.37759+00:00
-- url     : https://prove2.me/submissions/c2840990-41d3-42eb-a92d-9822ca9e1944

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_79.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteGroupIdentificationFixedPlacesStatement
import Definitions.hex_57.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodCharacterSetIdempotentCoeffCoefficientStatement
import Definitions.hex_22.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperUnipotentGenericCharacterMemIntegralFieldStatement
import Definitions.hex_4a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnFaceLevelsBaseLevelSymmetricLevelStatement
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiLevelPairCompatibleOfColumnLevelsStatement
import Definitions.hex_e3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteGroupGoodSetLevelsCharacters
import Theorems.hex_d3.hex_fc.Thm_GlobalTheory_Mem_R3_Grp_coeff_conj_of_central
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Grp
namespace GlobalTheory.Mem.R3.Grp
theorem _root_.solution : ∀ (X : Stages) (px : PreX X.B.toPre) (eR : Gc X.B px ≃* G0g X.toD7.nd) (Xg : Finset (Gc X.B px → X.B.LL)), GoodSet X (px := px) eR Xg → X.toD7.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g X.toD7.nd)) → ∀ a b : Gc X.B px, (idemOf Xg).coeff (a * b * a⁻¹) = (idemOf Xg).coeff b := by
  intro X px eR Xg hgood hc a b
  apply X.B.embLL.injective
  rw [hgood.2, hgood.2, map_mul eR, map_mul eR, map_inv eR]
  exact coeff_conj_of_central _ (Subalgebra.mem_center_iff.1 hc) _ _
end GlobalTheory.Mem.R3.Grp
