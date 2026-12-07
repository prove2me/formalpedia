-- Prove2me | solution 1 for GlobalTheory.T.unipotent_radical_of_gamma_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:01:48.0953+00:00
-- url     : https://prove2.me/submissions/26be1230-f67c-41c2-9c38-d2caaad00729

import Mathlib
import Definitions.hex_61.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizer
import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizerStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e8.hex_fc.Thm_GlobalTheory_SplitCoord_UnipDual_unipRad_dual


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
theorem _root_.solution : ∀ (R : Type) [Field R] (m n : ℕ) (e : GlobalTheory.SplitCoord.Ix m ≃ Fin n) (K : GL (Fin m) R) (N N' : GL (Fin n) R),
    N ∈ GlobalTheory.SmGL.unipRad R e →
    (N : Matrix (Fin n) (Fin n) R)ᵀ * GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) * (N' : Matrix (Fin n) (Fin n) R) =
      GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) →
    N' ∈ GlobalTheory.SmGL.unipRad R e := by
  first | exact @GlobalTheory.SplitCoord.UnipDual.unipRad_dual | exact GlobalTheory.SplitCoord.UnipDual.unipRad_dual | (intros; apply GlobalTheory.SplitCoord.UnipDual.unipRad_dual <;> assumption)
end _root_.GlobalTheory.T
