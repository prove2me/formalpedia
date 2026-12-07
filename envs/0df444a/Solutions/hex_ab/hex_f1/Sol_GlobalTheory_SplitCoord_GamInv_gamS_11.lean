-- Prove2me | solution 1 for GlobalTheory.SplitCoord.GamInv.gamS_11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:55.542284+00:00
-- url     : https://prove2.me/submissions/fc382007-27ca-4e70-b12a-4cbaf1dfcf77

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGamma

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
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GamInv
open GlobalTheory.SplitCoord
namespace GlobalTheory.SplitCoord.GamInv
theorem _root_.solution {R : Type} [Ring R] {m : ℕ} (K : Matrix (Fin m) (Fin m) R)
    (a : Fin (GlobalTheory.IndLineGL.blk3 m 1)) (b : Fin (GlobalTheory.IndLineGL.blk3 m 1)) : gamS K ⟨1, a⟩ ⟨1, b⟩ = K a b := rfl
end GlobalTheory.SplitCoord.GamInv
