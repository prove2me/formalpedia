-- Prove2me | solution 1 for GlobalTheory.T.mem_unipotent_radical_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:07.845803+00:00
-- url     : https://prove2.me/submissions/6b7eee47-6fd4-4482-aafa-adecf56cfcc7

import Mathlib
import Definitions.hex_1f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIff
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_0a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIffStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_70.hex_5d.Thm_GlobalTheory_Cusp_IsoFlag_mem_unip_iff
import Theorems.hex_5a.hex_88.Thm_GlobalTheory_UnipSet_mem_unip_iff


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n n₁ : ℕ)
    (X : Spc F E n) (H : Plane E n n₁) (u : UA σ X.J), u ∈ unip σ X H ↔
      (mat u *ᵥ incV F H.x = incV F H.x ∧ ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x) := by
  first | exact @GlobalTheory.UnipSet.mem_unip_iff | exact GlobalTheory.UnipSet.mem_unip_iff | (intros; apply GlobalTheory.UnipSet.mem_unip_iff <;> assumption)
end _root_.GlobalTheory.T
