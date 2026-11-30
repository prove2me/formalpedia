-- Prove2me | solution 1 for GlobalTheory.LatVac.RatDual.mem_mul_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:12:27.793757+00:00
-- url     : https://prove2.me/submissions/d228eb09-43e5-4914-9d9f-1d036efbc046

import Mathlib
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_a8.hex_21.Thm_Formalism_L2_Pj_dual_eq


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
    (h : ∀ a : 𝓞 D.host.E, ∃ n : ℤ, Algebra.trace ℚ D.host.E (D.host.xi0 * (a * z)) = n) :
    z ∈ D.host.AA * D.host.AAbar := by
  have hP := Formalism.IndefR.Fin.factPrincipalDatum
  have hξ := cmHost_imaginaryGenerator_ne_zero hP D
  have hz : D.host.xi0 * z ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
    rw [FractionalIdeal.mem_dual
      (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) _ _ _)]
    intro a ha
    rw [FractionalIdeal.mem_one_iff] at ha
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨n, hn⟩ := h c
    rw [Algebra.traceForm_apply, mul_assoc, mul_comm z]
    exact ⟨n, (eq_intCast (algebraMap ℤ ℚ) _).trans hn.symm⟩
  rw [← dual_eq hP D] at hz
  have h4 := FractionalIdeal.mul_mem_mul
    (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0⁻¹) hz
  have e1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0⁻¹ *
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0 * D.host.AA * D.host.AAbar) =
      D.host.AA * D.host.AAbar := by
    rw [mul_assoc, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hξ,
      FractionalIdeal.spanSingleton_one, one_mul]
  rwa [e1, ← mul_assoc, inv_mul_cancel₀ hξ, one_mul] at h4
end GlobalTheory.LatVac.RatDual
