-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.dpExp_bijOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:21:04.018468+00:00
-- url     : https://prove2.me/submissions/9db1fe04-1d34-40f6-a66e-73538e02f1ce

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Theorems.hex_e7.hex_f2.Thm_GlobalTheory_Cris_ExpBij_dpFil_anti
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_Cris_ExpBij_mul_mem_dpFil
import Theorems.hex_5e.hex_8b.Thm_GlobalTheory_Cris_ExpBij_dpFil_le
import Theorems.hex_fa.hex_c5.Thm_GlobalTheory_Cris_ExpBij_mem_dpFil_one
import Theorems.hex_2e.hex_36.Thm_GlobalTheory_Cris_ExpBij_dpow_mem_dpFil_mul
import Theorems.hex_96.hex_4e.Thm_GlobalTheory_Cris_IsNilDP_dpExp_add_eq_mul
import Theorems.hex_2a.hex_61.Thm_GlobalTheory_Cris_dpExp_eq_sum_range_of_vanish
import Theorems.hex_e6.hex_70.Thm_GlobalTheory_Cris_dpExp_zero
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
variable {δ}
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
variable {δ}
namespace GlobalTheory.Cris.ExpBij
namespace _root_.GlobalTheory.Cris.ExpBij
theorem _root_.solution : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J),
    _root_.GlobalTheory.Cris.IsNilDP δ → Set.BijOn (_root_.GlobalTheory.Cris.dpExp δ) (J : Set B) {u | u - 1 ∈ J} := by
  intro B _ J δ hδ
  obtain ⟨N, hN⟩ := id hδ
  have hbot : _root_.GlobalTheory.Cris.ExpBij.dpFil δ N = ⊥ := by
    refine le_bot_iff.1 (Ideal.span_le.2 ?_)
    rintro x ⟨l, hl, hs, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_bot]
    exact hN l hl hs
  have hvan : ∀ a ∈ J, ∀ n, N ≤ n → δ.dpow n a = 0 := fun a ha n hn => by
    simpa using hN [(n, a)] (by simpa using ha) (by simpa using hn)
  have hexp : ∀ a ∈ J, _root_.GlobalTheory.Cris.dpExp δ a = ∑ n ∈ Finset.range (N + 2), δ.dpow n a :=
    fun a ha => _root_.GlobalTheory.Cris.dpExp_eq_sum_range_of_vanish δ a (N + 2) fun n hn => hvan a ha n (by omega)
  have hkey : ∀ k, 1 ≤ k → ∀ c ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ k,
      _root_.GlobalTheory.Cris.dpExp δ c - 1 - c ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ (k + 1) := by
    intro k hk c hc
    have hcJ := _root_.GlobalTheory.Cris.ExpBij.dpFil_le δ hk hc
    rw [hexp c hcJ, Finset.sum_range_succ', Finset.sum_range_succ', δ.dpow_zero hcJ]
    have h1 : δ.dpow (0 + 1) c = c := by
      rw [zero_add]
      exact δ.dpow_one hcJ
    rw [h1, show ∀ s : B, s + c + 1 - 1 - c = s from fun s => by ring]
    refine Ideal.sum_mem _ fun i _ => ?_
    exact _root_.GlobalTheory.Cris.ExpBij.dpFil_anti δ (by nlinarith)
      (_root_.GlobalTheory.Cris.ExpBij.dpow_mem_dpFil_mul δ hk hc (i + 1 + 1))
  have hJ1 : ∀ x ∈ J, x ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ 1 := fun x hx =>
    _root_.GlobalTheory.Cris.ExpBij.mem_dpFil_one δ hx
  have hmaps : ∀ a ∈ J, _root_.GlobalTheory.Cris.dpExp δ a - 1 ∈ J := by
    intro a ha
    have h2 := _root_.GlobalTheory.Cris.ExpBij.dpFil_le δ (by norm_num) (hkey 1 le_rfl a (hJ1 a ha))
    have h3 := J.add_mem h2 ha
    rwa [sub_add_cancel] at h3
  refine ⟨fun a ha => hmaps a ha, ?_, ?_⟩
  · intro a ha b hb hab
    have hzero : ∀ c ∈ J, _root_.GlobalTheory.Cris.dpExp δ c = 1 → c = 0 := by
      intro c hc h1
      have hall : ∀ k, 1 ≤ k → c ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hJ1 c hc
        | succ k hk ih =>
          have h := neg_mem (hkey k hk c ih)
          rw [h1] at h
          simpa using h
      have hc' := _root_.GlobalTheory.Cris.ExpBij.dpFil_anti δ (Nat.le_succ N) (hall (N + 1) (by omega))
      rw [hbot] at hc'
      exact (Submodule.mem_bot _).1 hc'
    have hsum : _root_.GlobalTheory.Cris.dpExp δ (b + -a) = 1 := by
      rw [hδ.dpExp_add_eq_mul hb (J.neg_mem ha), ← hab, ← hδ.dpExp_add_eq_mul ha (J.neg_mem ha),
        add_neg_cancel, _root_.GlobalTheory.Cris.dpExp_zero]
    exact (add_neg_eq_zero.1 (hzero (b + -a) (J.add_mem hb (J.neg_mem ha)) hsum)).symm
  · intro u hu
    have hu' : u - 1 ∈ J := hu
    have happrox : ∀ k, 1 ≤ k → ∃ a ∈ J, _root_.GlobalTheory.Cris.dpExp δ a - u ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        refine ⟨0, J.zero_mem, ?_⟩
        rw [_root_.GlobalTheory.Cris.dpExp_zero]
        apply hJ1
        have h := J.neg_mem hu'
        rwa [neg_sub] at h
      | succ k hk ih =>
        obtain ⟨a, ha, hd⟩ := ih
        obtain ⟨d, hd_eq⟩ : ∃ d, d = _root_.GlobalTheory.Cris.dpExp δ a - u := ⟨_, rfl⟩
        rw [← hd_eq] at hd
        have hdJ : d ∈ J := _root_.GlobalTheory.Cris.ExpBij.dpFil_le δ hk hd
        refine ⟨a + -d, J.add_mem ha (J.neg_mem hdJ), ?_⟩
        have hr := hkey k hk (-d) (neg_mem hd)
        rw [hδ.dpExp_add_eq_mul ha (J.neg_mem hdJ)]
        have hid : _root_.GlobalTheory.Cris.dpExp δ a * _root_.GlobalTheory.Cris.dpExp δ (-d) - u =
            -((_root_.GlobalTheory.Cris.dpExp δ a - 1) * d) +
              _root_.GlobalTheory.Cris.dpExp δ a * (_root_.GlobalTheory.Cris.dpExp δ (-d) - 1 - -d) := by
          rw [hd_eq]
          ring
        rw [hid]
        refine Ideal.add_mem _ (neg_mem ?_) (Ideal.mul_mem_left _ _ hr)
        have h := _root_.GlobalTheory.Cris.ExpBij.mul_mem_dpFil δ (hJ1 _ (hmaps a ha)) hd
        rwa [show 1 + k = k + 1 from add_comm 1 k] at h
    obtain ⟨a, ha, h⟩ := happrox (N + 1) (by omega)
    have h' := _root_.GlobalTheory.Cris.ExpBij.dpFil_anti δ (Nat.le_succ N) h
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at h'
    exact ⟨a, ha, h'⟩
end _root_.GlobalTheory.Cris.ExpBij
end GlobalTheory.Cris.ExpBij
