-- Prove2me | solution 1 for GlobalTheory.LeviGramDual.gamInv_01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:34:28.135808+00:00
-- url     : https://prove2.me/submissions/77d4582d-d720-4db3-98e2-b21c409fc853

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique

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
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
variable {R : Type} [Ring R] {m : ℕ} (K : Matrix (Fin m) (Fin m) R)
namespace GlobalTheory.LeviGramDual
theorem _root_.solution (i : Fin (blk3 m 0)) (j : Fin (blk3 m 1)) : gamInv K ⟨0, i⟩ ⟨1, j⟩ = 0 := rfl
end GlobalTheory.LeviGramDual
