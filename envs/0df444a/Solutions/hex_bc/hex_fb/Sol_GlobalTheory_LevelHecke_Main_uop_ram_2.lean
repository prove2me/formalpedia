-- Prove2me | solution 2 for GlobalTheory.LevelHecke.Main.uop_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:54:50.774448+00:00
-- url     : https://prove2.me/submissions/82803d8b-8d02-477a-aada-d2800ae7ac94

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
import Theorems.hex_77.hex_e9.Thm_GlobalTheory_LevelHecke_Main_uop_mem
import Theorems.hex_a0.hex_1f.Thm_GlobalTheory_LevelHecke_Main_uop_rho
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (hok : ∀ x, (p x).Ok (T.atT.res v)) (φ : LT.Fn D u 0) (hφ : φ ∈ (D.mem u).A.Mram) : LT.Uop D u 0 v φ ∈ (D.mem u).A.Mram := by
  have h1 : φ ∈ (D.fm u).Fi 0 := by rw [(D.fm u).Fi_zero]; exact hφ.1
  refine ⟨by rw [← (D.fm u).Fi_zero]; exact uop_mem T v p hp hy φ h1, (Submodule.mem_iInf _).2 fun v' => ?_⟩
  have h2 : (D.mem u).A.Nm v' φ = 0 := (Submodule.mem_iInf _).1 hφ.2 v'
  show (D.mem u).A.Nm v' _ = 0
  unfold ColumnsAtT.Nm at h2 ⊢
  rw [LinearMap.sum_apply] at h2 ⊢
  rw [Finset.sum_congr rfl (fun a _ => uop_rho T v p hp hy hok φ h1 v' a), ← map_sum, h2, map_zero]
end GlobalTheory.LevelHecke.Main
