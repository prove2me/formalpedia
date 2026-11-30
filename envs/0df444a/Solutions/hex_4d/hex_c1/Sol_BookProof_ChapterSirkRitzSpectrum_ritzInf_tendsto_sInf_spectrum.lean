-- Prove2me | solution 1 for BookProof.ChapterSirkRitzSpectrum.ritzInf_tendsto_sInf_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T09:58:00.383343+00:00
-- url     : https://prove2.me/submissions/fb246979-6fa5-4d83-99db-7b7cb3f17cf9

-- Generated from ChapterSirkRitzSpectrum.lean — solution of BookProof.ChapterSirkRitzSpectrum.ritzInf_tendsto_sInf_spectrum
import Mathlib
import Definitions.hex_1f.hex_13.Def_ChapterSirkRitzSpectrum
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Theorems.hex_50.hex_02.Thm_BookProof_ChapterSirkRitzSpectrum_sInf_spectrum_eq_rayleighInf
import Theorems.hex_00.hex_82.Thm_BookProof_ChapterSirkRitzSpectrum_ritzInf_finiteModeDomain_eq_rayleighInf
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_a2.hex_fb.Def_ChapterYangMillsFriedrichsLimit
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Theorems.hex_81.hex_c5.Thm_BookProof_HermiteGalerkin_ritzInf_tendsto_domainInf

open BookProof.FarisLavine
open BookProof.ChapterSirkRitzSpectrum
open BookProof.HermiteGalerkin
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsFriedrichsLimit








noncomputable section


open Filter Topology RCLike ContinuousLinearMap ComplexOrder Pointwise

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

set_option maxHeartbeats 1000000 in
theorem solution [Nontrivial F] (A : F →L[ℂ] F) (hsa : IsSelfAdjoint A)
    (hpos : ∀ u : F, 0 ≤ (inner ℂ u (A u) : ℂ).re) (b : HilbertBasis ℕ ℂ F) :
    Tendsto (fun m : ℕ => ritzInf (finiteModeRestrict A b) (galerkinSpan b (m + 1))) atTop
      (nhds (sInf (spectrum ℝ A))) := by

  have hq : ∀ x : finiteModeDomain b, 0 ≤ quadForm (finiteModeRestrict A b) x :=
    fun x => hpos _
  have hlim := ritzInf_tendsto_domainInf b (finiteModeRestrict A b) hq
  rw [sInf_spectrum_eq_rayleighInf A hsa, ← ritzInf_finiteModeDomain_eq_rayleighInf A b]
  exact hlim
