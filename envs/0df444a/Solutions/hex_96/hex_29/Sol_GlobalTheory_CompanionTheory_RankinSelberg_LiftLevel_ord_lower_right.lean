-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.ord_lower_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:53.07578+00:00
-- url     : https://prove2.me/submissions/ea7145fd-04b0-4df3-8182-ebb1bcd2b7a1

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacter
import Theorems.hex_69.hex_6f.Thm_GlobalTheory_CompanionTheory_RankinSelberg_LiftLevel_mem_integer_iff_ord
import Theorems.hex_6e.hex_b1.Thm_GlobalTheory_CompanionTheory_RankinSelberg_LiftLevel_inv_mul_mem_of_ord_le
import Theorems.hex_b2.hex_5a.Thm_GlobalTheory_CompanionTheory_RankinSelberg_LiftLevel_le_ord_of_mem
import Theorems.hex_cb.hex_3f.Thm_GroundTheory_Automorphic_GodementSectionLocal_ord_det_eq_zero
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) {x : GL (Fin 2) F} {d : Fˣ} (h : GammaZeroLevelMembership n x d) :
    ord (d : F) = 0 := by
  obtain ⟨hx, hc, hd⟩ := h
  have hxi := ((GLnLocal.mem_integralGL_iff F 2).1 hx).1
  have hπ : ((unifUnit F : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h0 : 0 ≤ ord (d : F) := (mem_integer_iff_ord d.ne_zero).1 (hd ▸ hxi 1 1)
  by_contra hne
  have h1 : ord ((unifUnit F : Fˣ) : F) ≤ ord (x 1 1) := by
    rw [ord_unifUnit, ← hd]; omega
  have hd' := inv_mul_mem_of_ord_le hπ (y := x 1 1) fun _ => h1
  have hc' := inv_mul_mem_of_ord_le hπ (y := x 1 0) fun h0 => by
    have := le_ord_of_mem h0 hc
    rw [ord_unifUnit]; omega
  have hdet : ((unifUnit F : Fˣ) : F)⁻¹ * (Matrix.GeneralLinearGroup.det x : F) ∈ 𝒪[F] := by
    have : ((unifUnit F : Fˣ) : F)⁻¹ * (Matrix.GeneralLinearGroup.det x : F) =
        x 0 0 * (((unifUnit F : Fˣ) : F)⁻¹ * x 1 1) -
          x 0 1 * (((unifUnit F : Fˣ) : F)⁻¹ * x 1 0) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      ring
    rw [this]
    exact sub_mem (mul_mem (hxi 0 0) hd') (mul_mem (hxi 0 1) hc')
  have hz : ord (Matrix.GeneralLinearGroup.det x : F) = 0 := GodementSectionLocal.ord_det_eq_zero hx
  have hdn : (Matrix.GeneralLinearGroup.det x : F) ≠ 0 := Units.ne_zero _
  have := (mem_integer_iff_ord (mul_ne_zero (inv_ne_zero hπ) hdn)).1 hdet
  rw [ord_mul (inv_ne_zero hπ) hdn, ord_inv hπ, ord_unifUnit, hz] at this
  omega
end GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
