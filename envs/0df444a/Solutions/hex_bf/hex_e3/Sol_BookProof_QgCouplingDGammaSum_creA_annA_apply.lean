-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.creA_annA_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:23:13.269856+00:00
-- url     : https://prove2.me/submissions/fb223636-1eca-4c47-a699-5621a6708b7b

-- Generated from ChapterQgCouplingDGammaSum.lean — solution of BookProof.QgCouplingDGammaSum.creA_annA_apply
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Theorems.hex_d0.hex_f5.Thm_BookProof_FockSecondQuantization_annA_apply
import Theorems.hex_1a.hex_6b.Thm_BookProof_FockSecondQuantization_creA_apply
import Theorems.hex_45.hex_ee.Thm_BookProof_FockSecondQuantization_dn_self
import Theorems.hex_fa.hex_ce.Thm_BookProof_FockSecondQuantization_up_dn
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_2a.hex_b4.Def_ChapterNavierStokesFockCanonical
open BookProof.QgCouplingDGammaSum




open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) (u : FockAlg) (α : Conf) :
    creA k (annA k u) α = ((α k : ℝ) : ℂ) * u α := by

  rw [creA_apply, annA_apply]
  rcases Nat.eq_zero_or_pos (α k) with h0 | hpos
  · rw [h0]
    simp
  · have hk : 1 ≤ α k := hpos
    have hdn : ((dn k α) k : ℝ) + 1 = (α k : ℝ) := by
      rw [dn_self, Nat.cast_sub (R := ℝ) hk]
      ring
    rw [hdn, up_dn k hk, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
