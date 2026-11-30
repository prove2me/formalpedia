-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_proof_6fdd34023362
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:34.217401+00:00
-- url     : https://prove2.me/submissions/e83af3df-577e-4ea5-bfcc-c267e1f399c2

import Mathlib
import Definitions.hex_4c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutOneGeneratorSt
import Definitions.hex_e5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GlobalFunctionsIntegralSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_7a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestriction
import Definitions.hex_1d.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDimTie
import Definitions.hex_7d.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutOneGenerator
import Theorems.hex_da.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_mem_sub_of_mem_secs_d0e5952693ff
import Theorems.hex_ab.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_exists_eq_mul_of_le_2bf3338d8737
import Theorems.hex_8c.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_exists_algHom_ker_eq_25d620e9f09a
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_5c.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_DimTie_proof_28dc9e797b4e
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_56.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Restriction_proof_d94c101ca059
import Theorems.hex_a3.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_restrictData_isVeryAmpleBy_3c9207662ab4
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open CutOneGenerator
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace CutOneGenerator
theorem _root_.solution (hG : GlobalFunctionsIntegral.Statement.{u, w}) :
    CutOneGenerator.Statement.{u, w} := by
  intro k _ Ω _ _ N x n pp L s hW hL hs hgen
  obtain ⟨r, h, hV⟩ := hL
  obtain ⟨j, hXj⟩ := hW.relevant
  have hxj : x j ≠ 0 := by
    intro h0
    apply hXj
    apply hW.le
    rw [mem_primeOf_of_isHomogeneous x (isHomogeneous_X k j), aeval_X, h0]
  obtain ⟨hprime, hpt⟩ :=
    PrimeFiltration.Point.proof k Ω N x pp hW.isPrime hW.homog hW.le j hxj hXj
  obtain ⟨K', _, _, ψ, hker⟩ := @exists_algHom_ker_eq k _ _ _ _ (chartPrime pp hxj) hprime
  set y : Fin (N + 1) → K' := fun i => ψ (ratio hxj i) with hy
  have hpy : primeOf (S := k) y = pp := hpt K' ψ hker
  have hy0 : y j ≠ 0 := by
    have e : ratio (S := k) hxj j = 1 := Subtype.ext (div_self hxj)
    show ψ (ratio hxj j) ≠ 0
    rw [e, map_one]
    exact one_ne_zero
  have hxy : ∀ i, y i ≠ 0 → x i ≠ 0 := by
    intro i hyi hxi
    apply hyi
    have e : ratio (S := k) hxj i = 0 := Subtype.ext (by show x i / x j = 0; rw [hxi, zero_div])
    show ψ (ratio hxj i) = 0
    rw [e, map_zero]
  have hne : y ≠ 0 := Function.ne_iff.mpr ⟨j, hy0⟩
  obtain ⟨Q', ρ, hR, hV', hdim⟩ :=
    exists_restrictData_isVeryAmpleBy (by rw [hpy]; exact hW.le) hxy (singleChart hy0) L h hV
  have hWy : IsSubvar y (primeOf (S := k) y) (n + 1) := by
    rw [hpy]; exact ⟨hW.isPrime, hW.homog, hpy.le, hW.relevant, hW.dim⟩
  have hdy : dimCl k y = ((n + 1 : ℕ) : Cardinal) := (DimTie.proof k K' N y hne (n + 1)).mp hWy
  have hmul : ∀ t ∈ Q'.secs, ∀ i (hi : y i ≠ 0), ∃ b ∈ chartRing k y (singleChart hi), t = b * ρ s :=
    fun t ht i hi => exists_eq_mul_of_le hR hpy (singleChart hi) (mem_sub_of_mem_secs hs _)
      (hgen i (hxy i hi)) (mem_sub_of_mem_secs ht _)
  have hρs : ρ s ≠ 0 := by
    intro h0
    obtain ⟨Q'', hQ''⟩ := Q'.invertible (singleChart hy0)
    have hbot : Q'.sub (singleChart hy0) = ⊥ := (Submodule.eq_bot_iff _).mpr fun t ht => by
      obtain ⟨b, -, rfl⟩ := exists_eq_mul_of_le hR hpy (singleChart hy0) (mem_sub_of_mem_secs hs _)
        (hgen j (hxy j hy0)) ht
      rw [h0, mul_zero]
    rw [hbot, Submodule.bot_mul] at hQ''
    have h1 : (1 : K') ∈ (⊥ : Submodule (chartRing k y (singleChart hy0)) K') := by
      rw [hQ'']; exact Submodule.one_le.mp le_rfl
    exact one_ne_zero ((Submodule.mem_bot _).mp h1)
  have hint : ∀ l, IsIntegral k (ρ (h l) / ρ s) := fun l => hG k K' N y _ hne fun i hi => by
    obtain ⟨b, hb, he⟩ := hmul (ρ (h l)) (hV'.mem_secs l) i hi
    rw [he, mul_div_cancel_right₀ _ hρs]
    exact hb
  have halg : Algebra.IsAlgebraic k (funField (k := k) (ρ ∘ h)) := by
    apply IntermediateField.isAlgebraic_adjoin
    rintro _ ⟨i, l, -, rfl⟩
    have e : (ρ ∘ h) l / (ρ ∘ h) i = ρ (h l) / ρ s * (ρ (h i) / ρ s)⁻¹ := by
      rw [inv_div, div_mul_div_cancel₀ hρs]; rfl
    rw [e]
    exact (hint l).mul (hint i).inv
  have h0 : dimCl k (ρ ∘ h) = 0 := trdeg_eq_zero
  rw [← hdim, hdy] at h0
  exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp h0)
end CutOneGenerator
end GroundTheory.Heights₂.Heights.Kleiman
