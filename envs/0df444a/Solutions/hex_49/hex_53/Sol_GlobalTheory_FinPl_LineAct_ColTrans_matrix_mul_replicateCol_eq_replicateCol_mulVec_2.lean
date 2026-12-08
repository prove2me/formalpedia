-- Prove2me | solution 2 for GlobalTheory.FinPl.LineAct.ColTrans.matrix_mul_replicateCol_eq_replicateCol_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:43:08.762079+00:00
-- url     : https://prove2.me/submissions/46df8a7b-e61c-4f66-9ddc-2d612847de89

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualPickDot
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
import Definitions.hex_d8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaConjugateHalfPointTranslatesLastColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LineAct GlobalTheory.FinPl.LineAct.ColTrans
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {R : Type} [CommRing R] {m l : Type} [Fintype l] (A : Matrix m l R) (x : l → R) :
    A * replicateCol (Fin 1) x = replicateCol (Fin 1) (A *ᵥ x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
