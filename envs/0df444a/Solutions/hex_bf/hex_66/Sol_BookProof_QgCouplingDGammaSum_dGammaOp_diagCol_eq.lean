-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-12T06:21:22.628655+00:00
-- url     : https://prove2.me/submissions/b1564609-9e6e-4dd0-9454-c6d5d0d0fee9

-- Generated from ChapterQgCouplingDGammaSum.lean — solution of BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Theorems.hex_04.hex_d3.Thm_BookProof_QgCouplingDGammaSum_dGamma_diagCol_apply
import Theorems.hex_02.hex_92.Thm_BookProof_FockSecondQuantization_coe_dGammaOp
import Theorems.hex_33.hex_d6.Thm_BookProof_FockSecondQuantization_coe_fockEquiv_symm
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.QgCouplingDGammaSum




open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs
open BookProof.NavierStokesFlow.IkebeKato

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (lam : ℕ → ℝ) :
    dGammaOp (diagCol lam)
      = (diagMax (occEnergy lam)).comp
          (Submodule.inclusion (finiteModes_le_maxDom (occEnergy lam))) := by

  refine LinearMap.ext fun x => ?_
  refine lp.ext (funext fun α => ?_)
  have hx : ((x : lpFiniteModes Conf) : Fock) = toLp (fockEquiv.symm x) := coe_fockEquiv_symm x
  have hxα : ((x : lpFiniteModes Conf) : Fock) α = (fockEquiv.symm x) α := by
    rw [hx]; rfl
  rw [coe_dGammaOp]
  change (dGamma (diagCol lam) (fockEquiv.symm x)) α = _
  rw [dGamma_diagCol_apply]
  change ((occEnergy lam α : ℝ) : ℂ) * (fockEquiv.symm x) α
      = ((occEnergy lam α : ℝ) : ℂ) * (((x : lpFiniteModes Conf) : Fock) : Conf → ℂ) α
  rw [hxα]
