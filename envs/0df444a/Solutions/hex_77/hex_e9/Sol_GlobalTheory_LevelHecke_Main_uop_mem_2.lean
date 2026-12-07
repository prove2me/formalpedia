-- Prove2me | solution 2 for GlobalTheory.LevelHecke.Main.uop_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:34:33.353485+00:00
-- url     : https://prove2.me/submissions/4af7b3d0-f885-4ae6-9016-e8e960ba4fb1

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
import Theorems.hex_50.hex_36.Thm_GlobalTheory_LevelHecke_Main_mem_Fi
import Theorems.hex_ea.hex_b0.Thm_GlobalTheory_LevelHecke_Main_uop_rs
import Theorems.hex_57.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_level_places_not_bad
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8d.hex_5f.Thm_GlobalTheory_T_upwardOperator_mem_adelicForms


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
variable (v : (D.mem u).A.vT)
  (p : GA (sigD D) (gramN D 0 (Nat.zero_le _)) → Pr (𝓞 D.host.E) (Fin (D.R.N 0) → D.host.E) ((D.mem u).A.Fv v))
  (hp : PMap T.cls0.lev (T.atT.eV v).1 (T.atT.eV v).2 p) (hy : ∀ c, p (T.cls0.y c) = pc T.lv0 v c)
include hp hy
namespace GlobalTheory.LevelHecke.Main
theorem _root_.solution (φ : LT.Fn D u 0) (hφ : φ ∈ (D.fm u).Fi 0) : LT.Uop D u 0 v φ ∈ (D.fm u).Fi 0 := by
  obtain ⟨g, hg, rfl⟩ := (mem_Fi T φ).1 hφ
  rw [uop_rs T v p hp hy g hg.1, mem_Fi T]
  exact ⟨_, GlobalTheory.T.upwardOperator_mem_adelicForms _ _ _ _ _ _ _ _ _ T.cls0.lev (embT D) _ (T.atT.eV v).2 _ p (level_places_not_bad T.atT v) hp _ _ _ g hg, rfl⟩
end GlobalTheory.LevelHecke.Main
