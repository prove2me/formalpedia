-- Prove2me | solution 1 for GlobalTheory.ArchWeilCont.seminorm_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:00:47.539335+00:00
-- url     : https://prove2.me/submissions/bc10ff62-4f2d-46b4-b3b5-09c38cb72ccd

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Theorems.hex_83.hex_6f.Thm_GlobalTheory_ArchWeilCont_bounded_of_weakly_bounded
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchWeilCont
namespace GlobalTheory.ArchWeilCont
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (p : Seminorm ℂ V) {ι : Type} (x : ι → V)
    (h : ∀ (T : V →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c → (∀ v, ‖T v‖ ≤ c * p v) → ∃ C, ∀ i, ‖T (x i)‖ ≤ C) :
    ∃ C, ∀ i, p (x i) ≤ C := by
  letI : SeminormedAddCommGroup V := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace ℂ V := ⟨fun a v => (map_smul_eq_mul p a v).le⟩
  exact bounded_of_weakly_bounded x fun T => h T.toLinearMap ‖T‖ (norm_nonneg _) fun v => T.le_opNorm v
end GlobalTheory.ArchWeilCont
