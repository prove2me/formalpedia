-- Prove2me | solution 2 for GlobalTheory.GaloisDescent.fixedAlgEquiv_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:42.069647+00:00
-- url     : https://prove2.me/submissions/28e57c21-9154-48e1-bb34-2b5e970b645f

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_MvPolynomialIsHomogeneousComapWeighted
import Definitions.hex_07.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueHomogeneousIdealFixedSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open GlobalTheory GlobalTheory.GaloisDescent
variable {K L G A : Type*} [Field K] [Field L] [Algebra K L] [Group G] [MulSemiringAction G L]
  [Ring A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
  [MulSemiringAction G A] [SMulDistribClass G L A] [SMulCommClass G K A]
theorem solution [Finite G] [IsGaloisGroup G K L] (l : L)
    (a : FixedPoints.subalgebra K A G) : fixedAlgEquiv K L G A (l ⊗ₜ a) = l • (a : A) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
