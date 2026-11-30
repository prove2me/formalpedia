-- Prove2me | solution 1 for BookProof.TruncationGapLift.exists_galerkin_tail_decomp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T13:10:51.16986+00:00
-- url     : https://prove2.me/submissions/4d67f0c9-043f-4023-b197-db6b5a0069d0

-- Generated from ChapterTruncationGapLift.lean — solution of BookProof.TruncationGapLift.exists_galerkin_tail_decomp
import Mathlib
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
import Theorems.hex_c5.hex_c4.Thm_BookProof_TruncationGapLift_galerkinSpan_sup_tailSpan
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
open BookProof.TruncationGapLift



noncomputable section


open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.BandEnclosure
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

set_option maxHeartbeats 1000000 in
theorem solution (b : HilbertBasis ℕ ℂ F) (m : ℕ)
    {v : F} (hv : v ∈ finiteModeDomain b) :
    ∃ x ∈ galerkinSpan b m, ∃ w ∈ tailSpan b m, v = x + w := by

  rw [← galerkinSpan_sup_tailSpan b m, Submodule.mem_sup] at hv
  obtain ⟨x, hx, w, hw, hxw⟩ := hv
  exact ⟨x, hx, w, hw, hxw.symm⟩
