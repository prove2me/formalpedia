-- Prove2me | solution 1 for BookProof.PermSector.sectorOp_permOp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T19:54:54.657043+00:00
-- url     : https://prove2.me/submissions/c9cb61ba-9089-49df-ad5e-e102cf243056

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.sectorOp_permOp
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_7a.hex_39.Thm_BookProof_PermSector_inclPow_permOp
import Theorems.hex_a9.hex_d5.Thm_BookProof_PermSector_derPow_permOp
import Theorems.hex_d5.hex_22.Thm_BookProof_PermSector_permOp_mem_sectorDom
import Theorems.hex_61.hex_52.Thm_BookProof_TensorCore_sectorOp_apply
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
theorem solution (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : sectorDom Hs D₂ n) :
    sectorOp Hs D₂ A n ⟨permOp Hs n σ (x : (Hs.pow n).carrier),
        permOp_mem_sectorDom Hs D₂ n σ x.2⟩
      = permOp Hs n σ (sectorOp Hs D₂ A n x) := by

  obtain ⟨t, ht⟩ := x.2
  have hx : (x : (Hs.pow n).carrier) = inclPow Hs D₂ n t := ht.symm
  have hsw : permOp Hs n σ (x : (Hs.pow n).carrier)
      = inclPow Hs D₂ n (permOp (domSpace Hs D₂) n σ t) := by
    rw [inclPow_permOp, hx]
  rw [sectorOp_apply Hs D₂ A n _ _ hsw, sectorOp_apply Hs D₂ A n x t hx, derPow_permOp]
