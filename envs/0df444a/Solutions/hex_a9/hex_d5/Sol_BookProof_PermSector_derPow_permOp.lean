-- Prove2me | solution 1 for BookProof.PermSector.derPow_permOp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T17:17:08.743759+00:00
-- url     : https://prove2.me/submissions/b83cd9e9-c57e-42e2-bce3-b258fac1c931

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.derPow_permOp
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_56.hex_c4.Thm_BookProof_PermSector_good_permOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (σ : Equiv.Perm (Fin n))
    (t : ((domSpace Hs D₂).pow n).carrier) :
    derPow Hs D₂ A n (permOp (domSpace Hs D₂) n σ t)
      = permOp Hs n σ (derPow Hs D₂ A n t) := (good_permOp Hs D₂ A ⊤ n σ).der t
