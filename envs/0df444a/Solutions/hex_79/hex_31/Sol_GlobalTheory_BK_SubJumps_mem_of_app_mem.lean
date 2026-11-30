-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.mem_of_app_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:26:41.990555+00:00
-- url     : https://prove2.me/submissions/fb418220-a265-4f76-a69c-62029b184e6c

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_7b.hex_fd.Thm_GlobalTheory_BK_SubJumps_C_mem_invL
import Theorems.hex_cd.hex_39.Thm_GlobalTheory_BK_Hom_app_apply
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_BK_mem_vecs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q) (n : ℕ)
    (hΛ : ∀ τ : ZMod a, ∃ Λ : Matrix ι κ K⟦X⟧, (∀ i k, Λ i k ∈ A O K) ∧
      Λ * F.mat τ = (l : K) ^ n • (1 : Matrix ι ι K⟦X⟧))
    (k : ℤ) {v : Vec K a ι} (hv : F.app v ∈ shiftE l e k (Q.Mext (Rpi O K l e))) :
    v ∈ shiftE l e k (P.Mext (Rpi O K l e)) := by
  rw [mem_shiftE] at hv ⊢
  rw [← LinearMap.map_smul] at hv
  generalize Ezpow K l e (-k) • v = w at hv ⊢
  refine mem_tot.2 fun τ => mem_vecs.2 fun i => ?_
  obtain ⟨Λ, hΛA, hΛ⟩ := hΛ τ
  have h1 : Matrix.mulVec Λ (F.app w τ) = (l : K) ^ n • w τ := by
    rw [Hom.app_apply, Matrix.mulVec_mulVec, hΛ]
    first
      | rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      | (ext j; simp [Matrix.mulVec, dotProduct, Matrix.one_apply])
  have h2 : (Matrix.mulVec Λ (F.app w τ)) i ∈ Rpi O K l e := by
    simp only [Matrix.mulVec, dotProduct]
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (A_le_Rpi l e (hΛA i j))
      (mem_vecs.1 (mem_tot.1 hv τ) j)
  rw [h1, Pi.smul_apply, PowerSeries.smul_eq_C_mul] at h2
  have h3 := mul_mem (invL_A_le_Rpi l e (C_mem_invL (O := O) ((l : K) ^ n)⁻¹)) h2
  have hl : ((l : K) ^ n) ≠ 0 := by
    have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[l] K).injective).1 inferInstance
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul] at h3
end GlobalTheory.BK.SubJumps
