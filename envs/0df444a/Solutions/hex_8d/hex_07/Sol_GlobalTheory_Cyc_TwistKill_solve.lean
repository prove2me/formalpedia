-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistKill.solve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:04.69304+00:00
-- url     : https://prove2.me/submissions/aec59899-188e-4ec5-a37a-eb2fa959104d

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_fc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValIntStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_40.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegersStatement
import Definitions.hex_59.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerGeneratorMatrixPerturbationStatement
import Definitions.hex_6e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTateMaximalIdealKillsFirstCohomologyStatement
import Definitions.hex_e2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixedIffMemCompletedIntegersStatement
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundary
import Theorems.hex_33.hex_80.Thm_GlobalTheory_Cyc_TwistKill_hinf_le_gj
import Theorems.hex_b4.hex_10.Thm_GlobalTheory_Cyc_TwistKill_act_inC
import Theorems.hex_fb.hex_6d.Thm_GlobalTheory_Cyc_TwistKill_act_algebraMap
import Theorems.hex_1a.hex_d0.Thm_GlobalTheory_Cyc_TwistKill_norm_algebraMap
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_Cyc_TwistKill_norm_l_lt
import Theorems.hex_50.hex_d9.Thm_GlobalTheory_Cyc_TwistKill_norm_l_pow
import Theorems.hex_d9.hex_86.Thm_GlobalTheory_Cyc_TwistKill_ohat_norm
import Theorems.hex_cf.hex_0c.Thm_GlobalTheory_Cyc_TwistKill_exists_zeta
import Theorems.hex_c5.hex_a6.Thm_GlobalTheory_T_cyclotomicTower_fixed_iff_mem_completedIntegers
import Theorems.hex_cb.hex_03.Thm_GlobalTheory_T_cyclotomic_tower_generator_matrix_perturbation
import Theorems.hex_cf.hex_cd.Thm_GlobalTheory_T_padic_norm_zpow_sub_one_padicValInt
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_T_tate_decomposition_completed_cyclotomic_integers
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_TateDecomp_norm_l_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TwistKill
theorem _root_.solution {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (s : ℕ) (hs : Lev l s) (j : ℤ) (hj : j ≠ 0)
    (γ : GQ l) (hγ : IsGen χ K s γ) (w : PadicComplex l) (hw : w ∈ Ohat K) :
    ∃ z : PadicComplex l, ‖z‖ ≤ 1 ∧ (∀ h ∈ Hinf K, act h z = z) ∧
      chiC χ j γ * act γ z - z = (l : PadicComplex l) ^ (s + padicValInt l j) * w := by
  have hp : l.Prime := Fact.out
  obtain ⟨T1a, -, T1c, -⟩ := GlobalTheory.T.tate_decomposition_completed_cyclotomic_integers l act χ ha hχ K s hs.1
  obtain ⟨y, hy, x, hx, rfl⟩ := T1a w hw
  obtain ⟨ζ, hζ, hζK, hζn⟩ := exists_zeta K s hs.1
  have hrho : 0 < rho1 l := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  obtain ⟨v, hv, hv2⟩ := (GlobalTheory.T.cyclotomic_tower_generator_matrix_perturbation l act χ ha hχ K s hs γ hγ 1 (fun _ => 1)
    (by
      intro a b
      rw [Subsingleton.elim a b, Matrix.one_apply_eq]
      exact ⟨⟨1, (Ks K s).one_mem, by simp⟩, by simp⟩)
    (by intro a b; simpa using hrho) j).2 ζ hζ (fun _ => x) (fun _ => hx)
  have hv3 : chiC χ j γ * act γ (v 0) - v 0 = (ζ - 1) * x := by
    simpa [twAct] using congrFun hv2 0
  have hvO := T1c _ (hv 0)
  set n := s + padicValInt l j with hn
  have hval : ‖chiC χ j γ - 1‖ = ‖(l : PadicComplex l) ^ n‖ := by
    have := GlobalTheory.T.padic_norm_zpow_sub_one_padicValInt l s hs _ hγ.2 j hj
    rw [norm_l_pow, chiC, ← map_one (algebraMap ℚ_[l] (PadicComplex l)), ← map_sub,
      norm_algebraMap, Units.val_zpow_eq_zpow_val, this, hn]
    push_cast; rfl
  have hl0 : (l : PadicComplex l) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu0 : chiC χ j γ - 1 ≠ 0 := by
    rw [← norm_ne_zero_iff, hval, norm_ne_zero_iff]; exact pow_ne_zero _ hl0
  have hζ0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.one_lt)
  have hfix : ∀ g ∈ Gj K s, act g ((l : PadicComplex l) ^ n / (chiC χ j γ - 1) * y) =
      (l : PadicComplex l) ^ n / (chiC χ j γ - 1) * y := by
    intro g hg
    have h1 : act g (chiC χ j γ) = chiC χ j γ := act_algebraMap ha g _
    simp only [map_mul, map_div₀, map_pow, map_natCast, map_sub, map_one, h1,
      act_inC ha hg hy.1]
  have hfix2 : ∀ g ∈ Gj K s, act g ((l : PadicComplex l) ^ n / (ζ - 1)) =
      (l : PadicComplex l) ^ n / (ζ - 1) := by
    intro g hg
    simp only [map_div₀, map_pow, map_natCast, map_sub, map_one, act_inC ha hg hζK]
  refine ⟨(l : PadicComplex l) ^ n / (chiC χ j γ - 1) * y + (l : PadicComplex l) ^ n / (ζ - 1) * v 0,
    ?_, ?_, ?_⟩
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_div, hval, div_self (norm_ne_zero_iff.2 (pow_ne_zero _ hl0)), one_mul]
      exact hy.2
    · rw [norm_mul, norm_div]
      refine mul_le_one₀ ?_ (norm_nonneg _) (ohat_norm K hvO)
      rw [div_le_one (norm_pos_iff.2 hζ0), norm_pow]
      refine le_trans ?_ hζn
      have := hs.1
      exact pow_le_of_le_one (norm_nonneg _) norm_l_lt.le (by omega)
  · intro h hh
    rw [map_add, hfix h (hinf_le_gj K s hh), map_mul (act h) _ (v 0), hfix2 h (hinf_le_gj K s hh),
      (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ (ohat_norm K hvO)).2 hvO h hh]
  · rw [map_add, hfix γ hγ.1, map_mul (act γ) _ (v 0), hfix2 γ hγ.1]
    have e : chiC χ j γ * act γ (v 0) = v 0 + (ζ - 1) * x := by rw [← hv3]; ring
    have e1 : (l : PadicComplex l) ^ n / (chiC χ j γ - 1) * (chiC χ j γ - 1) = l ^ n :=
      div_mul_cancel₀ _ hu0
    have e2 : (l : PadicComplex l) ^ n / (ζ - 1) * (ζ - 1) = l ^ n := div_mul_cancel₀ _ hζ0
    linear_combination y * e1 + x * e2 + ((l : PadicComplex l) ^ n / (ζ - 1)) * e
end GlobalTheory.Cyc.TwistKill
