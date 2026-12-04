-- Prove2me | solution 1 for GlobalTheory.LevelHecke.Main.exists_dia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:17:27.293255+00:00
-- url     : https://prove2.me/submissions/79856572-0b7b-4554-87a4-90ac66db2a8d

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_b3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplaneStatement
import Definitions.hex_04.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNormStatement
import Definitions.hex_a3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeUnramifiedUniformizerStatement
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantLocalPairMapAdelicStatement
import Definitions.hex_84.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardLevelMoveIncidenceOfPairsStatement
import Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLatticeStatement
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpecStatement
import Definitions.hex_e2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorMemAdelicFormsStatement
import Definitions.hex_e8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardHeckeOperatorCommuteDiamondStatement
import Definitions.hex_e5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorPreservesRationalityStatement
import Definitions.hex_63.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedFormsCommensurableOfUStableInjectiveStatement
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeUOperatorRationalInvertibleRamifiedForms
import Theorems.hex_85.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_is_diamond_of_local_diamond
import Theorems.hex_08.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_diamond_of_split_idempotent
import Theorems.hex_34.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_splitAtT_of_tied
import Theorems.hex_6e.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_unit_lift_int_prime_field
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.Main
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u)
namespace GlobalTheory.LevelHecke.Main
theorem _root_.solution (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) :
    ∃ (k : ℤ) (δ : GA (sigD D) (gramN D 0 (Nat.zero_le _))), (k : (D.mem u).A.Fv v) = a ∧
      IsDia T.cls0.lev (T.atT.eV v).1 (T.atT.eV v).2 k δ := by
  obtain ⟨k, hk, hkT⟩ := unit_lift_int_prime_field (D.mem u).A.T_prime ((D.mem u).A.card_Fv v) a
  obtain ⟨e, he, hee, hσ⟩ := splitAtT_of_tied T.atT v
  obtain ⟨δ, hδ⟩ := is_diamond_of_local_diamond _ _ _ k
    (local_diamond_of_split_idempotent T.cls0.lev _ (T.atT.eV v).2 (D.mem u).A.T_prime k hkT e he hee hσ)
  exact ⟨k, δ, hk, hδ⟩
end GlobalTheory.LevelHecke.Main
