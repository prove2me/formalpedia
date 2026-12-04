-- Prove2me | solution 1 for GlobalTheory.CommonQuot.quot_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:26:06.392504+00:00
-- url     : https://prove2.me/submissions/715c4021-11fb-4bf8-ae15-94c7efe049ac

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_CommonQuot_exists_factor
import Theorems.hex_01.hex_42.Thm_GlobalTheory_CommonQuot_qmap_surj
import Theorems.hex_bd.hex_66.Thm_GlobalTheory_CommonQuot_qmap_eq_zero
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_CommonQuot_qmap_act
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
namespace GlobalTheory.CommonQuot
theorem _root_.solution {X Y : GKMod p q} (U : Submodule ℂ X.V) (hU : ∀ Z, ∀ y ∈ U, X.act Z y ∈ U)
    (f : X.V →ₗ[ℂ] Y.V) (hf : Function.Surjective f) (hfe : ∀ Z x, f (X.act Z x) = Y.act Z (f x))
    (hker : LinearMap.ker f ≤ U) :
    ∃ π : Y.V →ₗ[ℂ] (quotMod X U hU).V, GlobalTheory.RealLift.IsQuot Y (quotMod X U hU) π := by
  obtain ⟨π, hπ⟩ := exists_factor f hf (qmap X U hU)
    (fun x hx => qmap_eq_zero.2 (hker hx))
  refine ⟨π, fun n => ?_, fun Z y => ?_⟩
  · obtain ⟨x, rfl⟩ := qmap_surj X U hU n
    exact ⟨f x, hπ x⟩
  · obtain ⟨x, rfl⟩ := hf y
    rw [← hfe, hπ, hπ, qmap_act]
end GlobalTheory.CommonQuot
