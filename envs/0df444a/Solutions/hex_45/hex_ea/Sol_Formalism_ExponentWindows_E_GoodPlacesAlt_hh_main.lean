-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.hh_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:39:44.108131+00:00
-- url     : https://prove2.me/submissions/5942d574-c0ee-40f9-8b2c-266bb3d50799

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_9e.hex_14.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_gr
import Theorems.hex_58.hex_09.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_lc_pow
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm
import Theorems.hex_6e.hex_f6.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___C_ec54db3e6389
import Theorems.hex_ab.hex_29.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___lc_dca7a85df204


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {u₁ : O} (hE : B.GammaXUnitShape u₁) (h9 : L.P9) (c : ZMod n) {z : V}
    (hz : z ∈ sm X (L.N c)) (k : ℕ) :
    ∃ (b : ℕ → ℕ) (d : ℕ → V),
      (∀ r, 1 ≤ r → r ≤ k → hhA B.ℓ r + b r = hhA B.ℓ k ∧ d r ∈ L.N c) ∧
      (L.γ c (∑ r ∈ Finset.Ico 1 (k + 1), (B.lc ^ b r * X ^ r) • d r) -
        ∑ r ∈ Finset.Ico 1 (k + 1), (B.lc ^ b r * X ^ r) • d r) - B.lc ^ hhA B.ℓ k • z ∈
        sm (X ^ (k + 1)) (L.N c) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, fun r h1 h2 => by omega, ?_⟩
    simpa [hhA] using hz
  | succ k ih =>
    obtain ⟨b, d, hbd, hres⟩ := ih
    set v := ∑ r ∈ Finset.Ico 1 (k + 1), (B.lc ^ b r * X ^ r) • d r with hv
    obtain ⟨ρ, hρ, hρe⟩ := mem_sm.1 hres
    obtain ⟨ε, hε⟩ := hE.2 (k + 1) (by omega)
    set e := 1 + padicValNat B.ℓ (k + 1) with he
    set εi : O := ((ε⁻¹ : Oˣ) : O) with hεi
    have hρ' : -(C εi • ρ) ∈ L.N c := Submodule.neg_mem _ (Submodule.smul_mem _ _ hρ)
    refine ⟨fun r => if r = k + 1 then 0 else b r + e,
      fun r => if r = k + 1 then -(C εi • ρ) else d r, ?_, ?_⟩
    · intro r h1 h2
      by_cases hr : r = k + 1
      · subst hr
        simpa using hρ'
      · simp only [if_neg hr]
        obtain ⟨h3, h4⟩ := hbd r h1 (by omega)
        refine ⟨?_, h4⟩
        rw [hhA]
        omega
    · have hsum : ∑ r ∈ Finset.Ico 1 (k + 1 + 1),
          (B.lc ^ (if r = k + 1 then 0 else b r + e) * X ^ r) •
            (if r = k + 1 then -(C εi • ρ) else d r) =
          B.lc ^ e • v + (X : PowerSeries O) ^ (k + 1) • (-(C εi • ρ)) := by
        rw [Finset.sum_Ico_succ_top (by omega)]
        congr 1
        · rw [hv, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          have hne : r ≠ k + 1 := by
            have := Finset.mem_Ico.1 hr
            omega
          simp only [if_neg hne]
          rw [smul_smul]
          congr 1
          ring
        · simp
      rw [hsum]
      obtain ⟨w, hw, hwe⟩ := mem_sm.1 (hh_gr L hE.1 h9 c (k + 1) hρ)
      have hγ' : L.γ c ((X : PowerSeries O) ^ (k + 1) • (-(C εi • ρ))) =
          -(C εi • L.γ c ((X : PowerSeries O) ^ (k + 1) • ρ)) := by
        rw [smul_neg, map_neg, smul_comm, γ_C]
      have hc : (C εi : PowerSeries O) * (C (u₁ ^ (k + 1)) - 1) = B.lc ^ e := by
        rw [lc_pow, ← map_one (C (R := O)), ← map_sub, ← map_mul, hε, ← mul_assoc, hεi,
          Units.inv_mul, one_mul]
      have hP : ((C εi : PowerSeries O) * (C (u₁ ^ (k + 1)) - 1)) • (X : PowerSeries O) ^ (k + 1) • ρ
          = B.lc ^ e • (X : PowerSeries O) ^ (k + 1) • ρ := by rw [hc]
      have hfin : (L.γ c (B.lc ^ e • v + (X : PowerSeries O) ^ (k + 1) • (-(C εi • ρ))) -
          (B.lc ^ e • v + (X : PowerSeries O) ^ (k + 1) • (-(C εi • ρ)))) -
          B.lc ^ hhA B.ℓ (k + 1) • z = (X : PowerSeries O) ^ (k + 1 + 1) • (-(C εi • w)) := by
        have hG : L.γ c ((X : PowerSeries O) ^ (k + 1) • ρ) = (X : PowerSeries O) ^ (k + 1 + 1) • w +
            C (u₁ ^ (k + 1)) • (X : PowerSeries O) ^ (k + 1) • ρ := by rw [hwe]; abel
        have hγv : L.γ c v = (X : PowerSeries O) ^ (k + 1) • ρ + v + B.lc ^ hhA B.ℓ k • z := by
          rw [hρe]; abel
        have hP' : B.lc ^ e • (X : PowerSeries O) ^ (k + 1) • ρ =
            C εi • C (u₁ ^ (k + 1)) • (X : PowerSeries O) ^ (k + 1) • ρ -
              C εi • (X : PowerSeries O) ^ (k + 1) • ρ := by
          rw [← hP, mul_sub, mul_one, sub_smul, mul_smul]
        have hA : hhA B.ℓ (k + 1) = hhA B.ℓ k + e := rfl
        rw [map_add, γ_lc, hγ', hA, pow_add B.lc (hhA B.ℓ k) e, hG, hγv, smul_neg, smul_comm _ (C εi) ρ, smul_add,
          smul_add, hP']
        generalize (X : PowerSeries O) ^ (k + 1) • ρ = P
        simp only [smul_add, smul_neg, smul_smul, mul_comm]
        abel
      rw [hfin]
      exact smul_mem_sm _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hw))
end Formalism.ExponentWindows.E.GoodPlacesAlt
