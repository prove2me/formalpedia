-- Prove2me | solution 1 for BookProof.QuadFockEsa.symm_equiv_hermBasisN
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:34.893907+00:00
-- url     : https://prove2.me/submissions/d9219aa1-e708-4414-b1d2-cfad77a74549

-- Generated from ChapterQuadraticFockEsa.lean — theorem BookProof.QuadFockEsa.symm_equiv_hermBasisN
import Definitions.hex_a5.hex_9c.Def_ChapterGradedBandSchurEsa
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Theorems.hex_47.hex_4f.Thm_BookProof_HermiteBand_pgLp_hpsi
import Theorems.hex_ca.hex_1a.Thm_BookProof_FockSecondQuantization_opCol_apply
import Theorems.hex_7f.hex_8f.Thm_BookProof_YangMillsHermite_CoreRep_op_apply
open BookProof.HermiteBand
open BookProof.HermiteGalerkin
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
open BookProof.QuadFockEsa



open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.GradedBandSchur
open BookProof.FockSecondQuantization BookProof.NavierStokesFlow
open BookProof.HermiteGalerkin BookProof.FarisLavine
open BookProof.YangMillsHermite BookProof.FullQuadratic
open BookProof.NavierStokesFlow.DifferentialL2

noncomputable section

variable {d : ℕ}



theorem solution (e : ℕ ≃ (Fin d →₀ ℕ)) (k : ℕ) :
    (coreRepHerm e).equiv.symm ⟨hermBasisN e k, Submodule.subset_span ⟨k, rfl⟩⟩ = hpsi (e k) := by
  apply (coreRepHerm e).equiv.injective
  apply Subtype.ext
  simp only [LinearEquiv.apply_symm_apply, (coreRepHerm e).coe_equiv,
    hermBasisN_apply, pgLp_hpsi]
