-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.stD_lof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:39:04.346089+00:00
-- url     : https://prove2.me/submissions/83961f6f-246a-4cbc-a72e-bedfc8429a51

import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
import Definitions.hex_a6.hex_49.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCycleLocallyLowersTopDegreeOfRowExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleFoundations

namespace LateralTheory.EtaleFoundations
theorem _root_.solution {R : Type} [CommRing R] (C J : Cx R) (U : Scheme.{0}) (w w' : ℤ) (h : w + 1 = w') (a b : ℤ) (hab : a + b = w)
    (v : Sec (C.X a) U ⊗[ULift.{1} R] Sec (J.X b) U) :
    stD C J U w w' h (DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(a, b), hab⟩ v) =
      DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w'})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w'} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(a + 1, b), by omega⟩
          (TensorProduct.map ((C.d a (a + 1)).hom.app (op U)).hom LinearMap.id v) +
        (a.negOnePow : ℤ) • DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w'})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w'} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(a, b + 1), by omega⟩
          (TensorProduct.map LinearMap.id ((J.d b (b + 1)).hom.app (op U)).hom v) := by
  unfold stD
  rw [DirectSum.toModule_lof]
  rfl
end LateralTheory.EtaleFoundations
