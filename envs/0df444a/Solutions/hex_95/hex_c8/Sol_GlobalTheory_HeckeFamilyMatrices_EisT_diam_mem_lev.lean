-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.diam_mem_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:31.59756+00:00
-- url     : https://prove2.me/submissions/7502b341-1d06-47f7-8614-62e129b3cec3

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (N l q : ℕ) (hqN : (N : ℤ) ∣ (q : ℤ) - 1) (σ : SL(2, ℤ)) (h : IsDiam N l (q : ZMod N) σ) :
    σ ∈ Lev N l := by
  obtain ⟨h1, h2⟩ := h
  rw [Gamma0_mem] at h1
  have hq1 : ((q : ℤ) : ZMod N) = 1 := by
    rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp, ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using (dvd_neg.2 hqN)
  have c0 : ((σ 1 0 : ℤ) : ZMod (N * l)) = 0 := h1
  have cN : ((σ 1 0 : ℤ) : ZMod N) = 0 := by
    simpa using congrArg (ZMod.castHom (dvd_mul_right N l) (ZMod N)) c0
  have cl : ((σ 1 0 : ℤ) : ZMod l) = 0 := by
    simpa using congrArg (ZMod.castHom (dvd_mul_left l N) (ZMod l)) c0
  have d1 : ((σ 1 1 : ℤ) : ZMod N) = 1 := by rw [show ((σ 1 1 : ℤ) : ZMod N) = ((mat σ 1 1 : ℤ) : ZMod N) from rfl, h2]; simpa using hq1
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have := σ.2; rw [Matrix.det_fin_two] at this; exact this
  have a1 : ((σ 0 0 : ℤ) : ZMod N) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod N)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, d1, cN, mul_one, mul_zero, sub_zero] at this
    exact this
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [Gamma1_mem]; exact ⟨a1, d1, cN⟩
  · rw [Gamma0_mem]; exact cl
end GlobalTheory.HeckeFamilyMatrices.EisT
