-- Prove2me | solution 1 for BookProof.PermSector.exists_ne_zero_bosonic
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T17:17:17.790068+00:00
-- url     : https://prove2.me/submissions/60a0252d-cbfc-4e31-b5c1-8e862586ffbd

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.exists_ne_zero_bosonic
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_e0.hex_02.Thm_BookProof_PermSector_mem_bosonicSector_iff
import Theorems.hex_13.hex_46.Thm_BookProof_PermSector_purePow_mem_sectorCore
import Theorems.hex_65.hex_f2.Thm_BookProof_TensorPerm_purePow_ne_zero
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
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
theorem solution (n : ℕ) (hD : D ≤ D₂) {a : Hs.carrier} (haD : a ∈ D)
    (ha0 : a ≠ 0) : ∃ x : redDom (bosonicProj Hs n) (sectorCore Hs D₂ D n), x ≠ 0 := by

  set v : (Hs.pow n).carrier := purePow Hs n (fun _ => a) with hv
  have hcore : v ∈ sectorCore Hs D₂ D n :=
    purePow_mem_sectorCore Hs D₂ D n _ hD (fun _ => haD)
  have hsec : v ∈ sector (bosonicProj Hs n) := by
    refine (mem_bosonicSector_iff Hs n).mpr (fun σ => ?_)
    rw [hv, permOp_purePow]
    rfl
  have hv0 : v ≠ 0 := purePow_ne_zero Hs (fun _ => ha0)
  refine ⟨⟨⟨v, hsec⟩, hcore⟩, ?_⟩
  intro h
  exact hv0 (by simpa using congrArg Subtype.val (congrArg Subtype.val h))
