-- Prove2me | solution 1 for BookProof.PermSector.mem_fermionicSector_iff
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:59:45.704645+00:00
-- url     : https://prove2.me/submissions/f847ab2b-f25a-4ff4-914f-8535402f430d

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.mem_fermionicSector_iff
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_1d.hex_25.Thm_BookProof_GroupAverage_UnitaryRep_mem_range_avgProj_iff
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_cd.hex_1e.Def_ChapterMaschkeFiniteGroup
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) {x : (Hs.pow n).carrier} :
    x ∈ sector (fermionicProj Hs n)
      ↔ ∀ σ : Equiv.Perm (Fin n),
          permOp Hs n σ x = ((Equiv.Perm.sign σ : ℤ) : ℂ) • x := by

  rw [sector, fermionicProj, (signRep Hs n).mem_range_avgProj_iff]
  have hsq : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  constructor
  · intro h σ
    have hσ := h σ⁻¹
    rw [signRep_act, inv_inv, Equiv.Perm.sign_inv] at hσ
    calc permOp Hs n σ x
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            (((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp Hs n σ x) := by
          rw [smul_smul, hsq, one_smul]
      _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • x := by rw [hσ]
  · intro h σ
    rw [signRep_act, h σ⁻¹, Equiv.Perm.sign_inv, smul_smul, hsq, one_smul]
