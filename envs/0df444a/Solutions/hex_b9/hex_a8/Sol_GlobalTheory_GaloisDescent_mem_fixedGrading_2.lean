-- Prove2me | solution 2 for GlobalTheory.GaloisDescent.mem_fixedGrading
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:43.280543+00:00
-- url     : https://prove2.me/submissions/2cc0b84f-f043-48fc-aee9-b711de96ab4d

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
variable {ι : Type*} (𝒜 : ι → Submodule L A)
omit [MulSemiringAction G L] [SMulDistribClass G L A]
theorem solution {i : ι} {a : FixedPoints.subalgebra K A G} :
    a ∈ fixedGrading K G 𝒜 i ↔ (a : A) ∈ 𝒜 i := by 
  exact Iff.rfl
