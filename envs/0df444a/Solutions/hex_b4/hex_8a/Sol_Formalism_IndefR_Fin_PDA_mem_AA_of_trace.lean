-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDA.mem_AA_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:14:04.232485+00:00
-- url     : https://prove2.me/submissions/22426266-046d-404b-a710-0ede67d6c664

import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_7c.hex_ab.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDualOfBasis
import Theorems.hex_ac.hex_64.Thm_Formalism_IndefR_Fin_PDA_xi_AA_AAbar
import Theorems.hex_40.hex_ab.Thm_P2M_Formalism_IndefR_Fin_PDA_one_ne_zero__793b707acc59
import Theorems.hex_71.hex_0f.Thm_P2M_Formalism_IndefR_Fin_PDA_dual_ne_zero__1c5ce5dc81a9
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_ea.hex_07.Thm_Formalism_L2_Pj_conj_mem_AA
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDA
open Formalism.IndefR.Fin Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
namespace Formalism.IndefR.Fin.PDA
theorem _root_.solution {z : D.host.E}
    (h : ∀ c ∈ D.host.AA, Algebra.trace D.host.F D.host.E (D.host.xi0 * (star c * z)) ∈ invDiff D.host.F) :
    z ∈ D.host.AA := by
  have hX := xi_AA_AAbar (D := D)
  have h10 : (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 := one_ne_zero'
  have hmem : ∀ j ∈ D.host.AAbar, D.host.xi0 * z * j ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
    intro j hj
    rw [FractionalIdeal.mem_dual h10]
    intro a ha
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    have hc : D.host.conj j ∈ D.host.AA := Formalism.L2.Pj.conj_mem_AA D hj
    have hco : D.host.conj j * star (algebraMap (𝓞 D.host.E) D.host.E o) ∈ D.host.AA := by
      have e : D.host.conj j * star (algebraMap (𝓞 D.host.E) D.host.E o) = starO o • D.host.conj j := by
        rw [Algebra.smul_def, mul_comm]; rfl
      rw [e]; exact Submodule.smul_mem _ _ hc
    obtain ⟨k, hk⟩ := h _ hco 1
    rw [show ((1 : 𝓞 D.host.F) : D.host.F) = 1 from rfl, mul_one] at hk
    have hs : star (D.host.conj j) = j := by
      rw [Formalism.BasicNotions.Examples₂.star_eq_conj, Formalism.MainNotions.UnusedSlot33.HK.conj_conj]
    have he : D.host.xi0 * (star (D.host.conj j * star (algebraMap (𝓞 D.host.E) D.host.E o)) * z) =
        D.host.xi0 * z * j * algebraMap (𝓞 D.host.E) D.host.E o := by
      rw [star_mul', star_star, hs]; ring
    rw [he] at hk
    refine ⟨k, ?_⟩
    rw [Algebra.traceForm_apply, ← Algebra.trace_trace (S := D.host.F), hk, eq_intCast]
  have hle : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) (D.host.xi0 * z) * D.host.AAbar ≤
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
    rw [FractionalIdeal.mul_le]
    intro i hi j hj
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hi
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r (hmem j hj)
  set Y := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0 * D.host.AAbar with hYdef
  have hAY : D.host.AA * Y = FractionalIdeal.dual ℤ ℚ 1 := by rw [← hX, hYdef]; ring
  have hY : Y ≠ 0 := by
    have h0 : D.host.AA * Y ≠ 0 := by rw [hAY]; exact dual_ne_zero'
    exact right_ne_zero_of_mul h0
  have hzY : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) z * Y ≤ D.host.AA * Y := by
    rw [hAY, hYdef, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, mul_comm z]
    exact hle
  have hsp : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) z ≤ D.host.AA :=
    calc FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) z
        = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) z * Y * Y⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hY, mul_one]
      _ ≤ D.host.AA * Y * Y⁻¹ := by gcongr
      _ = D.host.AA := by rw [mul_assoc, mul_inv_cancel₀ hY, mul_one]
  exact hsp (FractionalIdeal.mem_spanSingleton_self _ _)
end Formalism.IndefR.Fin.PDA
