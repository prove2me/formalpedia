-- Prove2me | solution 2 for GlobalTheory.SplitCoord.UnipDual.g01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:16.122423+00:00
-- url     : https://prove2.me/submissions/097d668f-8bd9-4d97-880b-7cf26b0ee57c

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
theorem solution (j : Fin m) : gamS K (i0 m) (i1 j) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
