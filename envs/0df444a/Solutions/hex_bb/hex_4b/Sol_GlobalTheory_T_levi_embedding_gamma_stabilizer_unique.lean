-- Prove2me | solution 1 for GlobalTheory.T.levi_embedding_gamma_stabilizer_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:50.941533+00:00
-- url     : https://prove2.me/submissions/30f35df0-a007-48e6-8f6c-ae639e6e8448

import Mathlib
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUniqueStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_50.hex_89.Thm_GlobalTheory_SplitCoord_eq_leviEmb_levDual_of_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [Field R] (m n : ℕ) (e : GlobalTheory.SplitCoord.Ix m ≃ Fin n) (K : GL (Fin m) R)
    (l : GlobalTheory.SmGL.Levi R (fun i : Fin 3 => Fin (GlobalTheory.IndLineGL.blk3 m i))) (N' : GL (Fin n) R),
    (GlobalTheory.SmGL.leviEmb R e l : Matrix (Fin n) (Fin n) R)ᵀ * GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) *
                 (N' : Matrix (Fin n) (Fin n) R) = GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) →
    N' = GlobalTheory.SmGL.leviEmb R e (GlobalTheory.SplitCoord.levDual K l) := by
  first | exact @GlobalTheory.SplitCoord.eq_leviEmb_levDual_of_gram | exact GlobalTheory.SplitCoord.eq_leviEmb_levDual_of_gram | (intros; apply GlobalTheory.SplitCoord.eq_leviEmb_levDual_of_gram <;> assumption)
end _root_.GlobalTheory.T
