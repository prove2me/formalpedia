-- Prove2me | solution 1 for GlobalTheory.SplitCoord.UnipDual.g11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:49:47.224055+00:00
-- url     : https://prove2.me/submissions/8a3db56a-d1b1-40b4-a97e-26fff8324e6c

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_61.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizer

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
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.UnipDual
open GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.EmbChart
variable {R : Type} [Field R] {m : ℕ}
variable (K : Matrix (Fin m) (Fin m) R) (A : Matrix (Ix m) (Ix m) R)
namespace GlobalTheory.SplitCoord.UnipDual
theorem _root_.solution (i j : Fin m) : gamS K (i1 i) (i1 j) = K i j := rfl
end GlobalTheory.SplitCoord.UnipDual
