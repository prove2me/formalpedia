-- Prove2me | solution 1 for Noba2021.Bridges.shiftedRealRunningSup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:41:06.061572+00:00
-- url     : https://prove2.me/submissions/86feb828-eec8-48be-8e74-9a7af7f071e0

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal
set_option autoImplicit false

theorem solution (p : ℝ≥0 → ℝ) (s t : ℝ) :
    (fun z : ℝ => p (z-s).toNNReal) '' Iic t = p '' Icc 0 (t-s).toNNReal ∧
    rsup (fun z => p (z-s).toNNReal) t = LevyExtrema.SBA.runSup p (t-s).toNNReal := by
  have H : (fun z : ℝ => p (z-s).toNNReal) '' Iic t = p '' Icc 0 (t-s).toNNReal := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z-s).toNNReal,⟨zero_le,Real.toNNReal_mono (sub_le_sub_right hz s)⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      by_cases h : s ≤ t
      · have ht : (u:ℝ) ≤ t-s := by
          have H := hu.2
          rw [← Real.coe_toNNReal (t-s) (sub_nonneg.mpr h)]
          exact_mod_cast H
        refine ⟨s+(u:ℝ),by change s+(u:ℝ) ≤ t; linarith,?_⟩
        change p (s+(u:ℝ)-s).toNNReal = p u
        rw [show s+(u:ℝ)-s=(u:ℝ) by ring,Real.toNNReal_coe]
      · have ht : (t-s).toNNReal=0 := Real.toNNReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))
        rw [ht] at hu
        have h0 : u=0 := le_antisymm hu.2 zero_le
        exact ⟨t,mem_Iic.mpr le_rfl,by change p (t-s).toNNReal = p u; rw [ht,h0]⟩
  refine ⟨H,?_⟩
  unfold LevyExtrema.SBA.runSup rsup
  rw [← H,iSup]
  congr 1
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
