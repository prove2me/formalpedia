-- Prove2me | solution 1 for GlobalTheory.LatVac.RatDual.mem_AA_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:01.371976+00:00
-- url     : https://prove2.me/submissions/41fcacfd-d79b-407c-8923-caa106b17172

import Mathlib
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Theorems.hex_b1.hex_a3.Thm_GlobalTheory_LatVac_RatDual_mem_mul_of_trace
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatVac GlobalTheory.LatVac.RatDual
open Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.LatVac.RatDual
theorem _root_.solution (D : D7) (z : D.host.E)
    (h : ∀ a ∈ D.host.AA, ∃ n : ℤ, Algebra.trace ℚ D.host.E (D.host.xi0 * (star a * z)) = n) :
    z ∈ D.host.AA := by
  have hAb : D.host.AAbar ≠ 0 := by
    intro h
    have h1 := Formalism.IndefR.Fin.factPrincipalDatum D.R D.host
    rw [h, mul_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hle : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) z *
      D.host.AAbar ≤ D.host.AA * D.host.AAbar := by
    rw [FractionalIdeal.spanSingleton_mul_le_iff]
    intro b hb
    refine mem_mul_of_trace D _ fun c => ?_
    have hcb : (c : D.host.E) * b ∈ D.host.AAbar :=
      Submodule.smul_mem (D.host.AAbar : Submodule (𝓞 D.host.E) D.host.E) c hb
    have := h _ (conj_mem_AA D hcb)
    have hs : star (D.host.conj ((c : D.host.E) * b)) = (c : D.host.E) * b :=
      (bridge_star_holds D.R D.host _).trans (conj_conj D _)
    rwa [hs, mul_assoc, mul_comm b] at this
  have hle2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) z ≤ D.host.AA := by
    calc FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) z
        = D.host.AAbar⁻¹ * (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E))
            z * D.host.AAbar) := by
          rw [mul_comm _ D.host.AAbar, ← mul_assoc, inv_mul_cancel₀ hAb, one_mul]
      _ ≤ D.host.AAbar⁻¹ * (D.host.AA * D.host.AAbar) := CovariantClass.elim D.host.AAbar⁻¹ hle
      _ = D.host.AA := by rw [mul_comm D.host.AA, ← mul_assoc, inv_mul_cancel₀ hAb, one_mul]
  exact hle2 (FractionalIdeal.mem_spanSingleton_self _ _)
end GlobalTheory.LatVac.RatDual
