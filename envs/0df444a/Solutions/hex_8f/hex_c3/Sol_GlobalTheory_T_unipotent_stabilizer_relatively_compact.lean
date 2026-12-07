-- Prove2me | solution 1 for GlobalTheory.T.unipotent_stabilizer_relatively_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:11:40.568429+00:00
-- url     : https://prove2.me/submissions/63bf1cc8-0348-4ac2-aa3d-ea5509657b2c

import Mathlib
import Definitions.hex_82.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompact
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompactStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1d.hex_1d.Thm_GlobalTheory_ThK_LemF_QuotInv_PowSet_exists_compact_zpowers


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
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (Y : Spc F E n) (v : Pl F) (x : Fin n → E) (q : stabAt σ Y (evFin F v) x), (mat q.1.1 - 1) ^ 3 = 0 →
    ∃ P : Set (Matrix (Fin n) (Fin n) (AE F E)), IsCompact P ∧
      ∀ g ∈ Subgroup.zpowers q, mat g.1.1 ∈ P ∧ mat g.1.1⁻¹ ∈ P := by
  first | exact @GlobalTheory.ThK.LemF.QuotInv.PowSet.exists_compact_zpowers | exact GlobalTheory.ThK.LemF.QuotInv.PowSet.exists_compact_zpowers | (intros; apply GlobalTheory.ThK.LemF.QuotInv.PowSet.exists_compact_zpowers <;> assumption)
end _root_.GlobalTheory.T
