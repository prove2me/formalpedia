-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.dGammaOp_add_col
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:36:12.806736+00:00
-- url     : https://prove2.me/submissions/1769dee8-d8dd-4546-9211-fe51b36612d7

-- Generated from ChapterQgCouplingDGammaSum.lean — solution of BookProof.QgCouplingDGammaSum.dGammaOp_add_col
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Theorems.hex_16.hex_eb.Thm_BookProof_QgCouplingDGammaSum_creVec_add
import Theorems.hex_02.hex_92.Thm_BookProof_FockSecondQuantization_coe_dGammaOp
import Theorems.hex_d2.hex_c9.Thm_BookProof_FockSecondQuantization_dGamma_eq_sum
import Theorems.hex_4b.hex_ea.Thm_BookProof_FockSecondQuantization_toLpL_apply
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.QgCouplingDGammaSum




open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (a b : ℕ → (ℕ →₀ ℂ)) (x : lpFiniteModes Conf) :
    dGammaOp (fun k => a k + b k) x = dGammaOp a x + dGammaOp b x := by

  rw [coe_dGammaOp, coe_dGammaOp, coe_dGammaOp,
    dGamma_eq_sum _ (Finset.Subset.refl (modes (fockEquiv.symm x))),
    dGamma_eq_sum a (Finset.Subset.refl (modes (fockEquiv.symm x))),
    dGamma_eq_sum b (Finset.Subset.refl (modes (fockEquiv.symm x))),
    ← toLpL_apply, ← toLpL_apply, ← toLpL_apply, ← map_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => creVec_add (a k) (b k) _
