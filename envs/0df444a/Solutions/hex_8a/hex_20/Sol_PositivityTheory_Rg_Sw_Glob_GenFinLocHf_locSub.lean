-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GenFinLocHf.locSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:03:43.965331+00:00
-- url     : https://prove2.me/submissions/82da2986-39f4-48b9-be17-93ed49302d14

import Definitions.hex_67.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocE
import Definitions.hex_55.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinSt
import Definitions.hex_04.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_CompFinSigR
import Theorems.hex_3c.hex_19.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocHf_locRing
import Theorems.hex_9d.hex_25.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocHf_unit_sub
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_42.hex_fe.Thm_GlobalTheory_CuspRep_det_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_4a.hex_a4.Thm_GlobalTheory_Mem_CovolTransport_cT_map
import Theorems.hex_cf.hex_a1.Thm_GlobalTheory_Mem_InfGroup_cT_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_f3.hex_65.Thm_GlobalTheory_StdUnn_Frame_block_matrix_map
import Theorems.hex_1d.hex_3a.Thm_GlobalTheory_UnitaryDoubleCoset_cT_map
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_UnitaryGlue_cT_map
import Theorems.hex_5c.hex_f8.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_blkDm_map
import Theorems.hex_61.hex_0a.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_block_matrix_map
import Theorems.hex_b5.hex_ea.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_cT_map
import Theorems.hex_61.hex_15.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_det_cT
import Theorems.hex_c5.hex_14.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_det_map
import Theorems.hex_49.hex_02.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_map_nonsing_inv
import Theorems.hex_4c.hex_c4.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_standard_symplectic_matrix_map
import Theorems.hex_ae.hex_d6.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_wIm_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.AdelicU GlobalTheory.StdUnn IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocHf
open PositivityTheory.Rg.Sw.Glob.GenFinLocAH
namespace PositivityTheory.Rg.Sw.Glob.GenFinLocHf
theorem _root_.solution (hF : LocRedField) (hS : LocRedSplit) {S : Type} [CommRing S] {n : ℕ} (O : Subring S) (τ : S →+* S) (σ : O →+* O)
    (hσ : ∀ a, σ (σ a) = a) (hc : ∀ x, O.subtype (σ x) = τ (O.subtype x)) (𝔪 : Ideal O) (h𝔪 : 𝔪.IsMaximal)
    (horb : ∀ 𝔫 : Ideal O, 𝔫.IsMaximal → 𝔫 = 𝔪 ∨ 𝔫 = 𝔪.comap σ) (M M' : Matrix (Fin (n + n)) (Fin (n + n)) S)
    (hM : ∀ i j, M i j ∈ O) (hM' : ∀ i j, M' i j ∈ O) (hMM : M * M' = 1) (hU : Formalism.UG.cT τ M * J2 S n * M = J2 S n) :
    ∃ (a : Matrix (Fin n) (Fin n) S) (I : Finset (Fin n)), (∀ i j, a i j ∈ O) ∧ (a.det ∈ O ∧ ∃ z' ∈ O, a.det * z' = 1) ∧
      ((blkDm (M * GlobalTheory.StdUnn.blk4 a 0 0 ((a.map τ).transpose)⁻¹ * wIm I)).det ∈ O ∧
        ∃ z' ∈ O, (blkDm (M * GlobalTheory.StdUnn.blk4 a 0 0 ((a.map τ).transpose)⁻¹ * wIm I)).det * z' = 1) := by
  obtain ⟨g, rfl⟩ : ∃ g : Matrix (Fin (n + n)) (Fin (n + n)) O, g.map O.subtype = M :=
    ⟨Matrix.of fun i j => ⟨M i j, hM i j⟩, by ext i j; rfl⟩
  obtain ⟨g', rfl⟩ : ∃ g : Matrix (Fin (n + n)) (Fin (n + n)) O, g.map O.subtype = M' :=
    ⟨Matrix.of fun i j => ⟨M' i j, hM' i j⟩, by ext i j; rfl⟩
  have hinj : Function.Injective (fun M : Matrix (Fin (n + n)) (Fin (n + n)) O => M.map O.subtype) :=
    Matrix.map_injective Subtype.val_injective
  have hUni : Uni σ g := by
    apply hinj
    change (Formalism.UG.cT σ g * J2 O n * g).map O.subtype = (J2 O n).map O.subtype
    rw [Matrix.map_mul, Matrix.map_mul, cT_map _ _ _ hc, standard_symplectic_matrix_map]
    exact hU
  have hdet : IsUnit g.det := by
    have e : g * g' = 1 := by
      apply hinj
      show (g * g').map O.subtype = (1 : Matrix (Fin (n + n)) (Fin (n + n)) O).map O.subtype
      rw [Matrix.map_mul, hMM, Matrix.map_one _ (map_zero _) (map_one _)]
    have e' := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_one] at e'
    exact ⟨⟨_, _, e', by rw [mul_comm]; exact e'⟩, rfl⟩
  obtain ⟨a, I, ha, hδ⟩ := locRing hF hS σ hσ 𝔪 h𝔪 horb g hUni hdet
  have hca : IsUnit (Formalism.UG.cT σ a).det := by rw [det_cT]; exact ha.map _
  refine ⟨a.map O.subtype, I, fun i j => (a i j).2, ?_, ?_⟩
  · rw [← det_map O.subtype a]; exact unit_sub O a.det ha
  · have e : blkDm (g.map O.subtype * GlobalTheory.StdUnn.blk4 (a.map O.subtype) 0 0 (((a.map O.subtype).map τ).transpose)⁻¹ * wIm I) =
        (blkDm (g * GlobalTheory.StdUnn.blk4 a 0 0 (Formalism.UG.cT σ a)⁻¹ * wIm I)).map O.subtype := by
      rw [blkDm_map, Matrix.map_mul, Matrix.map_mul, block_matrix_map, wIm_map, map_nonsing_inv O.subtype _ hca, cT_map _ _ _ hc a,
        Matrix.map_zero _ (map_zero O.subtype)]
      rfl
    rw [e, ← det_map O.subtype]
    exact unit_sub O _ hδ
end PositivityTheory.Rg.Sw.Glob.GenFinLocHf
