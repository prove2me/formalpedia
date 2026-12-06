-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.IsoMat.tr_mem_SmFun
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:34:25.469673+00:00
-- url     : https://prove2.me/submissions/f9d6fe46-1035-4e56-8963-5c84e26b2247

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_fd.hex_93.Thm_GlobalTheory_Mem_Isom_IsoMat_adP_mem
import Theorems.hex_c8.hex_1d.Thm_GlobalTheory_Mem_Isom_IsoMat_infMat_kap
import Theorems.hex_5a.hex_dc.Thm_GlobalTheory_Mem_Isom_IsoMat_map_conjM_one
import Theorems.hex_6c.hex_ae.Thm_GlobalTheory_Mem_Isom_IsoMat_pT_qT
import Theorems.hex_bd.hex_e2.Thm_GlobalTheory_Mem_Isom_IsoMat_rank_eq
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_Mem_Isom_exp_rect
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
theorem kap_mem_GinfC {k : GA D V} (hk : k ∈ GinfC V) : I.kap k ∈ GinfC V' :=
  Units.ext (I.map_conjM_one _ (congrArg Units.val hk))
end IsoMat
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
theorem kap_oneP (hθ : IsInfFam θ) {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) (t : ℝ) :
    I.kap (oneP θ V τ X t) = oneP θ V' τ (I.adP τ X) t := by
  have R := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V
  have R' := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V'
  have h1 := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ (GlobalTheory.SmoothAutCheck.exp_mem_UH (R.1 τ).2 hX t)
  have h2 := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V' τ (GlobalTheory.SmoothAutCheck.exp_mem_UH (R'.1 τ).2 (I.adP_mem hX) t)
  refine R'.2.2.1 _ (I.kap_mem_GinfC h1.1) _ h2.1 fun τ' => ?_
  rw [I.infMat_kap hθ]
  unfold oneP
  by_cases c : τ' = τ
  · subst c
    rw [h1.2.1, h2.2.1]
    exact exp_rect I.rank_eq (I.pT_qT τ') X t
  · rw [h1.2.2 τ' c, h2.2.2 τ' c, Matrix.mul_one, I.pT_qT]
end IsoMat
end GlobalTheory.Mem.Isom
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
theorem solution (hθ : IsInfFam θ) {φ : GA D V → ℂ} (hφ : φ ∈ GlobalTheory.Mem.AutSpace.SmFun θ V) :
    I.tr φ ∈ GlobalTheory.Mem.AutSpace.SmFun θ V' := by
  intro k τs Xs hX g
  have := hφ k τs (fun i => I.symm.adP (τs i) (Xs i)) (fun i => I.symm.adP_mem (hX i)) (I.kap.symm g)
  convert this using 2 with t
  unfold tr
  rw [map_mul, map_list_prod, List.map_ofFn]
  congr 3
  exact congrArg List.ofFn (funext fun i => I.symm.kap_oneP hθ (hX i) (t i))
