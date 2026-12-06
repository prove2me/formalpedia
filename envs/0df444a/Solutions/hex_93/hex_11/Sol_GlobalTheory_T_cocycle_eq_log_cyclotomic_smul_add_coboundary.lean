-- Prove2me | solution 1 for GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:40.542225+00:00
-- url     : https://prove2.me/submissions/4d8c619e-6904-41b9-91b1-1e49a82d56cd

import Mathlib
import Definitions.hex_63.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomic
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_Cyc_IsActC_continuous_orbit
import Theorems.hex_e7.hex_46.Thm_GlobalTheory_Cyc_LogClass_act_algebraMap
import Theorems.hex_9e.hex_46.Thm_GlobalTheory_Cyc_LogClass_act_inC
import Theorems.hex_2b.hex_5a.Thm_GlobalTheory_Cyc_LogClass_conj_hinf
import Theorems.hex_0a.hex_63.Thm_GlobalTheory_Cyc_LogClass_continuous_logC
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_Cyc_LogClass_exists_scale
import Theorems.hex_1f.hex_83.Thm_GlobalTheory_Cyc_LogClass_exists_zeta
import Theorems.hex_45.hex_8f.Thm_GlobalTheory_Cyc_LogClass_gj_le
import Theorems.hex_1b.hex_7e.Thm_GlobalTheory_Cyc_LogClass_hinf_le_gj
import Theorems.hex_81.hex_8e.Thm_GlobalTheory_Cyc_LogClass_logC_hinf
import Theorems.hex_65.hex_bd.Thm_GlobalTheory_Cyc_LogClass_logC_mem
import Theorems.hex_30.hex_a0.Thm_GlobalTheory_Cyc_LogClass_logC_mul
import Theorems.hex_a4.hex_59.Thm_GlobalTheory_Cyc_LogClass_logC_ne_zero
import Theorems.hex_3b.hex_ce.Thm_GlobalTheory_Cyc_LogClass_mem_inC_iff
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_Cyc_LogClass_modify
import Theorems.hex_d5.hex_5b.Thm_GlobalTheory_Cyc_LogClass_norm_l_lt
import Theorems.hex_fb.hex_15.Thm_GlobalTheory_Cyc_LogClass_norm_l_pow
import Theorems.hex_50.hex_82.Thm_GlobalTheory_Cyc_LogClass_norm_logC
import Theorems.hex_e5.hex_ea.Thm_GlobalTheory_Cyc_LogClass_ohat_norm
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_Cyc_LogClass_vanish
import Theorems.hex_c5.hex_a6.Thm_GlobalTheory_T_cyclotomicTower_fixed_iff_mem_completedIntegers
import Theorems.hex_75.hex_bc.Thm_GlobalTheory_T_cyclotomic_tate_maximalIdeal_kills_first_cohomology
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_T_exists_cyclotomicTowerLevelGenerator_properties
import Theorems.hex_58.hex_66.Thm_GlobalTheory_T_exists_tate_operator_levelComplement
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_T_tate_decomposition_completed_cyclotomic_integers
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.Cyc.LogClass
variable {l : ℕ} [Fact l.Prime]
theorem coeff_eq_zero {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (s : ℕ) (hs : Lev l s)
    (α : PadicComplex l) (hα : α ∈ inC (Ks K s)) (b : PadicComplex l)
    (hb : ∀ σ ∈ Gj K s, logC χ σ * α = act σ b - b) : α = 0 := by
  have hl0 : (l : PadicComplex l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨⟨γ, hγ⟩, -⟩ := GlobalTheory.T.exists_cyclotomicTowerLevelGenerator_properties l act χ ha hχ K s hs
  obtain ⟨T1a, T1b, -, -, T1e, -⟩ := GlobalTheory.T.tate_decomposition_completed_cyclotomic_integers l act χ ha hχ K s hs.1
  obtain ⟨n, hn⟩ := exists_scale b
  have hO : (l : PadicComplex l) ^ n * b ∈ Ohat K := by
    refine (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ hn).1 fun h hh => ?_
    have := hb h (hinf_le_gj K s hh)
    rw [logC_hinf hχ K hh, zero_mul, eq_comm, sub_eq_zero] at this
    rw [map_mul, map_pow, map_natCast, this]
  obtain ⟨y, hy, x, hx, hyx⟩ := T1a _ hO
  have h1 := congrArg (act γ) hyx
  rw [map_mul, map_pow, map_natCast, map_add, act_inC ha hγ.1 hy.1] at h1
  have h2 : logC χ γ * α = 0 := by
    refine T1b _ ?_ _ ((Xj K s).sub_mem (T1e γ (gj_le K s hγ.1) x hx) hx) n ?_
    · rw [mem_inC_iff]
      exact Subfield.mul_mem _ (logC_mem χ _ γ) hα
    · rw [hb γ hγ.1]
      linear_combination h1 - hyx
  exact (mul_eq_zero.1 h2).resolve_left (logC_ne_zero hs hγ)
end GlobalTheory.Cyc.LogClass
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.Cyc.LogClass
variable {l : ℕ} [Fact l.Prime]
theorem exists_coeff {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (s : ℕ) (hs : Lev l s)
    (c : GQ l → PadicComplex l) (hc : CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1} c) :
    ∃ α ∈ inC (Ks K s), ‖α‖ ≤ (l : ℝ) ^ (1 + s) ∧ ∃ b : PadicComplex l,
      ∀ σ ∈ Gj K s, c σ = logC χ σ * α + (act σ b - b) := by
  have hp : l.Prime := Fact.out
  have hle := hinf_le_gj K s
  have hl0 : (l : PadicComplex l) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlR : (0 : ℝ) < l := by exact_mod_cast hp.pos
  obtain ⟨x, hx, hx2⟩ := GlobalTheory.T.cyclotomic_tate_maximalIdeal_kills_first_cohomology l act ha K 1 (l : PadicComplex l)
    ⟨l, natCast_mem (Kinf K) l, by simp⟩ norm_l_lt (fun g _ => c g)
    ⟨continuousOn_pi.2 fun _ => hc.1.mono hle, fun g hg _ => hc.2.1 g (hle hg),
      fun g hg h hh => by
        funext k
        exact hc.2.2 g (hle hg) h (hle hh)⟩
  have hx3 : ∀ h ∈ Hinf K, (l : PadicComplex l) * c h = act h (x 0) - x 0 := fun h hh => by
    simpa using congrFun (hx2 h hh) 0
  have hc1 : CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1}
      (fun g => (l : PadicComplex l) * c g - (act g (x 0) - x 0)) := by
    have := modify ha hχ (Gj K s) 0 1 c (by simpa [chiC] using hc) (x 0) (hx 0)
    simpa [chiC] using this
  set c1 : GQ l → PadicComplex l :=
    fun g => (l : PadicComplex l) * c g - (act g (x 0) - x 0) with hc1def
  have hc1H : ∀ h ∈ Hinf K, c1 h = 0 := fun h hh => by
    simp only [hc1def, hx3 h hh, sub_self]
  obtain ⟨⟨γ, hγ⟩, hgen⟩ := GlobalTheory.T.exists_cyclotomicTowerLevelGenerator_properties l act χ ha hχ K s hs
  have hO : c1 γ ∈ Ohat K := by
    refine (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ (hc1.2.1 γ hγ.1)).1 fun h hh => ?_
    have hconj := conj_hinf hχ K s hγ.1 hh
    have e1 := hc1.2.2 h (hle hh) γ hγ.1
    have e2 := hc1.2.2 γ hγ.1 _ (hle hconj)
    have e3 : γ * (γ⁻¹ * h * γ) = h * γ := by group
    rw [e3, e1, hc1H h hh, hc1H _ hconj] at e2
    simpa using e2
  obtain ⟨T1a, -, T1c, -⟩ := GlobalTheory.T.tate_decomposition_completed_cyclotomic_integers l act χ ha hχ K s hs.1
  obtain ⟨y, hy, w, hw, hyw⟩ := T1a _ hO
  obtain ⟨ζ, hζ, hζK, -⟩ := exists_zeta K s hs.1
  have hζ0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.one_lt)
  obtain ⟨S, hS, -⟩ := GlobalTheory.T.exists_tate_operator_levelComplement l act χ ha hχ K s hs γ hγ ζ hζ
  obtain ⟨hv, hv2, -⟩ := hS w hw
  have hvO := T1c _ hv
  have hz : ∀ g ∈ Gj K s, act g (S w / (ζ - 1)) = act g (S w) / (ζ - 1) := fun g hg => by
    rw [map_div₀, map_sub, map_one, act_inC ha hg hζK]
  have hL0 := logC_ne_zero hs hγ
  have hβ : y / logC χ γ ∈ inC (Ks K s) := by
    rw [mem_inC_iff]
    exact Subfield.div_mem _ hy.1 (logC_mem χ _ γ)
  have key := vanish (Gj K s) (Hinf K) hle (fun g y => act g y) (fun g => by simp)
    (fun g => c1 g - logC χ g * (y / logC χ γ) - (act g (S w / (ζ - 1)) - S w / (ζ - 1)))
    ((hc1.1.sub ((continuous_logC hχ).mul continuous_const).continuousOn).sub
      ((GlobalTheory.Cyc.IsActC.continuous_orbit l act ha _).sub continuous_const).continuousOn)
    (fun g hg h hh => by
      have h1 := hc1.2.2 g hg h hh
      have h2 : act g (logC χ h) = logC χ h := act_algebraMap ha g _
      have h3 := act_inC ha hg hβ
      generalize S w / (ζ - 1) = z
      generalize y / logC χ γ = β at h3 ⊢
      clear_value c1
      simp only [h1, logC_mul hχ, map_sub, map_mul, h2, h3, RingAut.mul_apply]
      ring)
    γ hγ.1 (hgen γ hγ).2.2
    (fun h hh => by
      rw [hc1H h hh, logC_hinf hχ K hh, hz h (hle hh),
        (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ (ohat_norm K hvO)).2 hvO h hh]
      ring)
    (by
      rw [hz γ hγ.1, ← sub_div, hv2, hyw, mul_div_cancel₀ _ hL0, mul_div_cancel_left₀ _ hζ0]
      ring)
  refine ⟨y / logC χ γ / l, ?_, ?_, (x 0 + S w / (ζ - 1)) / l, fun σ hσ => ?_⟩
  · rw [mem_inC_iff]
    exact Subfield.div_mem _ hβ (natCast_mem _ l)
  · have h1 := norm_l_pow (l := l) 1
    rw [pow_one] at h1
    rw [norm_div, norm_div, norm_logC hs hγ, h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      div_inv_eq_mul, div_inv_eq_mul, mul_assoc, ← pow_add, add_comm s 1]
    exact mul_le_of_le_one_left (by positivity) hy.2
  · have := key σ hσ
    simp only [hc1def] at this
    rw [map_div₀ (act σ) _ (l : PadicComplex l), map_natCast, map_add]
    generalize S w / (ζ - 1) = z at this ⊢
    generalize y / logC χ γ = β at this ⊢
    field_simp
    linear_combination this
end GlobalTheory.Cyc.LogClass
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.Cyc.LogClass
variable {l : ℕ} [Fact l.Prime]
theorem image_H1_logChi : ∀ (l : ℕ) [Fact l.Prime] (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ), IsActC act → IsCyc χ → ∀ (K : FinExt l), ∀ s : ℕ, Lev l s → (∀ c : GQ l → PadicComplex l, CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1} c → ∃ α ∈ inC (Ks K s), ‖α‖ ≤ (l : ℝ) ^ (1 + s) ∧ ∃ b : PadicComplex l, ∀ σ ∈ Gj K s, c σ = algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α + (act σ b - b)) ∧ ∀ α ∈ inC (Ks K s), ∀ b : PadicComplex l, (∀ σ ∈ Gj K s, algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α = act σ b - b) → α = 0 :=
  fun _ _ _ _ ha hχ K s hs =>
    ⟨fun c hc => exists_coeff ha hχ K s hs c hc, fun α hα b hb => coeff_eq_zero ha hχ K s hs α hα b hb⟩
end GlobalTheory.Cyc.LogClass
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ), IsActC act → IsCyc χ → ∀ (K : FinExt l), ∀ s : ℕ, Lev l s → (∀ c : GQ l → PadicComplex l, CocOn (Gj K s) (fun g y => act g y) {y | ‖y‖ ≤ 1} c → ∃ α ∈ inC (Ks K s), ‖α‖ ≤ (l : ℝ) ^ (1 + s) ∧ ∃ b : PadicComplex l, ∀ σ ∈ Gj K s, c σ = algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α + (act σ b - b)) ∧ ∀ α ∈ inC (Ks K s), ∀ b : PadicComplex l, (∀ σ ∈ Gj K s, algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * α = act σ b - b) → α = 0 := by
  first | exact @GlobalTheory.Cyc.LogClass.image_H1_logChi | exact GlobalTheory.Cyc.LogClass.image_H1_logChi | (intros; apply GlobalTheory.Cyc.LogClass.image_H1_logChi <;> assumption)
