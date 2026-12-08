-- Prove2me | solution 1 for GlobalTheory.Unf.FB.UniRad.besselFlagElement_mul_basePoint_eq_basePoint_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:47.28913+00:00
-- url     : https://prove2.me/submissions/9ea7f39c-5dfa-4451-bddf-161142059309

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_Unf_FB_UniRad_mul_fourierBesselBasePoint_castSucc_column
import Theorems.hex_a6.hex_24.Thm_GlobalTheory_Unf_FB_UniRad_mul_fourierBesselBasePoint_last_column
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_Unf_FB_UniRad_fourierBesselBasePoint_mul_eq
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_82.hex_00.Thm_GlobalTheory_MixModel_HypDec_levi_jX
import Theorems.hex_05.hex_8f.Thm_GlobalTheory_MixModel_HypDec_nB_j0
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nB_jX
import Theorems.hex_28.hex_80.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_levi_inclAnisotropic
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)
namespace GlobalTheory.Unf.FB.UniRad
theorem _root_.solution {U : Mx D (σ + 1) (σ + 1)} (hU : ∀ i j : Fin (σ + 1), (j < i → U i j = 0) ∧ U i i = 1)
    (a : GL (Fin σ) (AE D)) (ha : a.1 = blk U) (b : Mx D σ B.V₀.rank)
    (hbz : a.1 *ᵥ (b *ᵥ ratV (vecB B.o B.ζ)) = fun i => U (Fin.castSucc i) (Fin.last σ)) :
    mt B.V (B.d.levi a * B.d.nB b) ⬝ x0 B = x0 B ⬝ U := by
  have hX : mt B.V (B.d.levi a * B.d.nB b) ⬝ B.d.jX = B.d.jX ⬝ a.1 := by
    rw [mt_mul, Matrix.mul_assoc, B.d.nB_jX, B.d.levi_jX]
  have h0 : mt B.V (B.d.levi a * B.d.nB b) ⬝ B.d.j0 = B.d.j0 + B.d.jX ⬝ (a.1 ⬝ b) := by
    rw [mt_mul, Matrix.mul_assoc, B.d.nB_j0, Matrix.mul_add, B.d.wittDecomp_levi_inclAnisotropic, ← Matrix.mul_assoc, B.d.levi_jX,
      Matrix.mul_assoc]
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [mul_fourierBesselBasePoint_last_column, fourierBesselBasePoint_mul_eq, Matrix.mulVec_mulVec, h0, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hbz, Pi.add_apply, (hU (Fin.last σ) (Fin.last σ)).2, mul_one]
    exact add_comm _ _
  · rw [mul_fourierBesselBasePoint_castSucc_column, fourierBesselBasePoint_mul_eq, hX, (hU (Fin.last σ) (Fin.castSucc j)).1 (Fin.castSucc_lt_last j), mul_zero, add_zero,
      Matrix.mul_apply, ha]
    rfl
end GlobalTheory.Unf.FB.UniRad
