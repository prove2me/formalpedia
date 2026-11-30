-- Prove2me | solution 1 for BookProof.QuadFockEsa.dGamma_hermCol_essentiallySelfAdjointOn_core
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T21:30:55.63584+00:00
-- url     : https://prove2.me/submissions/c0375356-fb08-4c2d-8723-aa0b1a6260f1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterQuadraticFockEsa.lean — solution of BookProof.QuadFockEsa.dGamma_hermCol_essentiallySelfAdjointOn_core
import Mathlib
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Theorems.hex_36.hex_b1.Thm_BookProof_QuadFockEsa_gradedBand_of_isBand2
import Theorems.hex_61.hex_a2.Thm_BookProof_FockSecondQuantization_isHermCol_opCol
import Theorems.hex_17.hex_0a.Thm_BookProof_GradedBandSchur_dGamma_essentiallySelfAdjointOn_core_gradedBand
import Theorems.hex_2e.hex_3c.Thm_BookProof_YangMillsHermite_CoreRep_symmetricOn_op
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_a5.hex_9c.Def_ChapterGradedBandSchurEsa
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.QuadFockEsa




open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.GradedBandSchur
open BookProof.FockSecondQuantization BookProof.NavierStokesFlow
open BookProof.HermiteGalerkin BookProof.FarisLavine
open BookProof.YangMillsHermite BookProof.FullQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.FockSecondQuantization
open BookProof.HermiteBand
open BookProof.HermiteGalerkin
open BookProof.HermiteProductCore
open BookProof.YangMillsHermite

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (e : ℕ ≃ (Fin d →₀ ℕ))
    {T : Module.End ℂ (MvPolynomial (Fin d) ℂ)} (hsym : PolySym T) (h : IsBand2 T) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp (hermCol e T)) := by

  obtain ⟨M, C, hC, hcard, hband, hent⟩ := gradedBand_of_isBand2 e h
  exact dGamma_essentiallySelfAdjointOn_core_gradedBand (deg := fun k => (e k).degree)
    (D := 2) (M := M) hC (isHermCol_opCol ((coreRepHerm e).symmetricOn_op hsym))
    hcard hband hent
