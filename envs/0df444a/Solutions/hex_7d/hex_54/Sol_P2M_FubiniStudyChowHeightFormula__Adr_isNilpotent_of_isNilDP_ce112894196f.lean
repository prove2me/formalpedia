-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_isNilpotent_of_isNilDP_ce112894196f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:21:21.955645+00:00
-- url     : https://prove2.me/submissions/1a29259a-7272-4d67-b84f-312e8d6f1535

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_f3.hex_a5.Thm_GlobalTheory_Cris_IsNilDP_exists_dpow_eq_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d6.hex_7e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
import Theorems.hex_a3.hex_86.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {P A B C : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C]
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution {J : Ideal B} {δ : DividedPowers J} (h : IsNilDP δ) : IsNilpotent J := by
  obtain ⟨N, hN⟩ := h.exists_dpow_eq_zero
  have hexp : ∀ xs : List B, (∀ x ∈ xs, x ∈ J) → ∀ y ∈ J, ∀ n, N ≤ n →
      PowerSeries.coeff n ((xs.map fun x => δ.exp x - 1).prod * δ.exp y) = 0 := by
    intro xs
    induction xs with
    | nil =>
      intro _ y _ n hn
      simp [DividedPowers.exp, PowerSeries.coeff_mk, hN n hn]
    | cons x xs ih =>
      intro hxs y hy n hn
      have hx : x ∈ J := hxs x (by simp)
      have hxs' : ∀ z ∈ xs, z ∈ J := fun z hz => hxs z (by simp [hz])
      have e : (List.map (fun x => δ.exp x - 1) (x :: xs)).prod * δ.exp y
          = (xs.map fun x => δ.exp x - 1).prod * δ.exp (x + y)
            - (xs.map fun x => δ.exp x - 1).prod * δ.exp y := by
        rw [δ.exp_add hx hy, List.map_cons, List.prod_cons]
        ring
      rw [e, map_sub, ih hxs' (x + y) (J.add_mem hx hy) n hn, ih hxs' y hy n hn, sub_zero]
  have hone : δ.exp 0 = 1 := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [DividedPowers.exp, δ.dpow_zero J.zero_mem]
    · simp [DividedPowers.exp, PowerSeries.coeff_one, δ.dpow_eval_zero hn.ne', hn.ne']
  have hfac : ∀ xs : List B, (∀ x ∈ xs, x ∈ J) → ∃ G : PowerSeries B,
      (xs.map fun x => δ.exp x - 1).prod = PowerSeries.X ^ xs.length * G ∧
        PowerSeries.constantCoeff G = xs.prod := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨1, by simp, by simp⟩
    | cons x xs ih =>
      intro hxs
      have hx : x ∈ J := hxs x (by simp)
      obtain ⟨G, hG, hG0⟩ := ih (fun z hz => hxs z (by simp [hz]))
      refine ⟨PowerSeries.mk (fun n => δ.dpow (n + 1) x) * G, ?_, ?_⟩
      · have ex : δ.exp x - 1 = PowerSeries.X * PowerSeries.mk (fun n => δ.dpow (n + 1) x) := by
          ext n
          rcases n with _ | n
          · simp [DividedPowers.exp, δ.dpow_zero hx]
          · rw [PowerSeries.coeff_succ_X_mul]
            simp [DividedPowers.exp, PowerSeries.coeff_one]
        rw [List.map_cons, List.prod_cons, hG, ex, List.length_cons, pow_succ]
        ring
      · rw [map_mul, hG0, List.prod_cons, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_mk, zero_add, δ.dpow_one hx]
  have hprod : ∀ xs : List B, (∀ x ∈ xs, x ∈ J) → N ≤ xs.length → xs.prod = 0 := by
    intro xs hxs hlen
    obtain ⟨G, hG, hG0⟩ := hfac xs hxs
    have := hexp xs hxs 0 J.zero_mem xs.length hlen
    rw [hone, mul_one, hG] at this
    have e2 := PowerSeries.coeff_X_pow_mul G xs.length 0
    rw [zero_add] at e2
    rw [e2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0] at this
    exact this
  have key : ∀ n, ∀ z ∈ J ^ n, ∀ xs : List B, (∀ x ∈ xs, x ∈ J) → N ≤ n + xs.length →
      z * xs.prod = 0 := by
    intro n
    induction n with
    | zero =>
      intro z _ xs hxs hlen
      rw [hprod xs hxs (by simpa using hlen), mul_zero]
    | succ n ih =>
      intro z hz xs hxs hlen
      rw [pow_succ'] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        have := ih b hb (a :: xs) (fun x hx' => by
          rcases List.mem_cons.1 hx' with rfl | hx'
          · exact ha
          · exact hxs x hx') (by simp; omega)
        rw [List.prod_cons] at this
        rw [← this]
        ring
      · intro u v hu hv
        rw [add_mul, hu, hv, add_zero]
  refine ⟨N, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  intro z hz
  have := key N z hz [] (by simp) (by simp)
  simpa using this
end FubiniStudyChowHeightFormula₂.Adr
