-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.torusAverage_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:03.548662+00:00
-- url     : https://prove2.me/submissions/580c6d13-54ce-422a-923f-4c1e6bd28593

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
import Theorems.hex_f7.hex_a0.Thm_GlobalTheory_CompanionTheory_FexTheta_mem_unQ_iff_ord_eq_zero
import Theorems.hex_00.hex_6b.Thm_GlobalTheory_CompanionTheory_FexTheta_measurePreserving_shiftEquiv
import Theorems.hex_c7.hex_28.Thm_GlobalTheory_CompanionTheory_FexTheta_tu_shift_mem
import Theorems.hex_f6.hex_16.Thm_GlobalTheory_CompanionTheory_FexTheta_tu_shift_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta
namespace GlobalTheory.CompanionTheory.FexTheta
theorem _root_.solution (Sv : Finset Pl) (f : ∀ v : Pl, (Qv v)ˣ → ℂ)
    (hinv : ∀ v ∉ Sv, ∀ x, ∀ e ∈ unQ v, f v (x * e) = f v x)
    (k : ∀ v : Pl, (Qv v)ˣ) (m' : Pl →₀ ℤ) (hk : ∀ v, ord ((k v : (Qv v)ˣ) : Qv v) = m' v)
    (m : Pl →₀ ℤ) :
    ∫ u, ∏ᶠ v, f v (tu Sv m u v * k v) ∂muU Sv = ∫ u, ∏ᶠ v, f v (tu Sv (m + m') u v) ∂muU Sv := by
  obtain ⟨e, hek⟩ : ∃ e : ∀ v : Pl, (Qv v)ˣ, ∀ v, e v = k v * unifUnit (Qv v) ^ (-(m' v)) := ⟨_, fun _ => rfl⟩
  have heU : ∀ v, e v ∈ unQ v := by
    intro v
    rw [mem_unQ_iff_ord_eq_zero, hek, ord_units_mul, ord_unifUnit_zpow, hk]
    omega
  have hΦ := measurePreserving_shiftEquiv Sv e heU
  rw [← hΦ.integral_comp' (fun u => ∏ᶠ v, f v (tu Sv (m + m') u v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  refine finprod_congr fun v => ?_
  by_cases hv : v ∈ Sv
  · rw [tu_shift_mem Sv e k m' m hek u hv]
  · rw [tu_shift_not_mem Sv e k m' m hek u hv, hinv v hv _ _ (heU v)]
end GlobalTheory.CompanionTheory.FexTheta
