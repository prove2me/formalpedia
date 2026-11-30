-- Prove2me | solution 1 for GlobalTheory.NModHigh.isoCoef_mem_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:48:40.43943+00:00
-- url     : https://prove2.me/submissions/f7e51cef-451c-45ce-aa09-f63f975dedf8

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_NModHigh_C_mem_A
import Theorems.hex_db.hex_e9.Thm_GlobalTheory_NModHigh_norm_e
import Theorems.hex_b8.hex_bf.Thm_GlobalTheory_BK_TameGal_norm_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_300
namespace GlobalTheory.NModHigh
theorem _root_.solution (c : ZMod e) (ζ : rootsOfUnity e K) (τ : ZMod a) :
    isoCoef l a c ζ τ ∈ A O K := by
  refine C_mem_A (le_of_eq ?_)
  rw [norm_mul, norm_inv, norm_e l a, norm_pow, TameGal.norm_root, one_pow, inv_one, one_mul]
end GlobalTheory.NModHigh
