-- Prove2me | solution 1 for SimpleMenus.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-10T15:22:36.963422+00:00
-- url     : https://prove2.me/submissions/b77876b6-0477-49eb-8eb0-fe5faf550508

import Mathlib
import Definitions.hex_f2.hex_2b.Def_SimpleMenus_pay
import Definitions.hex_b7.hex_95.Def_SimpleMenus_rev
import Definitions.hex_5f.hex_71.Def_SimpleMenus_opt
import Definitions.hex_8e.hex_e6.Def_SimpleMenus_ambiguitySet
import Definitions.hex_d6.hex_69.Def_SimpleMenus_CR
import Definitions.hex_1a.hex_77.Def_SimpleMenus_IsPiece
import Definitions.hex_37.hex_f6.Def_SimpleMenus_Assumption1
import Definitions.hex_e3.hex_87.Def_SimpleMenus_ConstraintQualification
import Definitions.hex_62.hex_7b.Def_SimpleMenus_value3
import Theorems.hex_49.hex_bf.Thm_SimpleMenus_prop_1_homogenization
import Theorems.hex_55.hex_93.Thm_SimpleMenus_prop_1_pointwise_duality

open MeasureTheory Set SimpleMenus

private lemma pay_nonneg {vbar : ℝ} {n : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n)) (w : ℝ) :
    0 ≤ pay v x w := by
  unfold pay
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (hx.1 l) (hv_range l).1
  · exact le_refl 0

private lemma rev_nonneg {vbar : ℝ} {n : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n)) (F : Measure ℝ) :
    0 ≤ rev v x F :=
  integral_nonneg (pay_nonneg hv_range hx)

private lemma opt_bddAbove {vbar : ℝ} (hvbar : 0 ≤ vbar) {F : Measure ℝ}
    [IsProbabilityMeasure F] :
    BddAbove (range fun p : Icc (0 : ℝ) vbar => (p : ℝ) * (F (Ici (p : ℝ))).toReal) := by
  refine ⟨vbar, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h1 : (F (Ici (p : ℝ))).toReal ≤ 1 := by
    have hle : F (Ici (p : ℝ)) ≤ F univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  calc (p : ℝ) * (F (Ici (p : ℝ))).toReal
      ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 p.2.1
    _ = (p : ℝ) := mul_one _
    _ ≤ vbar := p.2.2

private lemma coe_le_CR_iff {vbar : ℝ} {K n : ℕ} {phi : Fin K → ℝ → ℝ} {v x : Fin n → ℝ}
    (hvbar : 0 ≤ vbar) (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n))
    (r : ℝ) :
    ((r : ℝ) : EReal) ≤ CR vbar phi v x ↔
      ∀ p ∈ Icc 0 vbar, ((r * p : ℝ) : EReal) ≤ natureValue vbar phi v x p := by
  constructor
  · intro hCR p hp
    unfold natureValue
    refine le_iInf₂ fun F hF => le_iInf fun hpos => ?_
    have hprob : IsProbabilityMeasure F := hF.1
    have hrev_nn : 0 ≤ rev v x F := rev_nonneg hv_range hx F
    have hF_toReal_pos : 0 < (F (Ici p)).toReal :=
      ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top F (Ici p))
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    rcases eq_or_lt_of_le hp.1 with hp0 | hp_pos
    · have hmul0 : r * p = 0 := by rw [← hp0, mul_zero]
      rw [hmul0]
      exact div_nonneg hrev_nn (le_of_lt hF_toReal_pos)
    · rcases le_or_gt r 0 with hr_le | hr_pos
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hr_le hp.1)
          (div_nonneg hrev_nn (le_of_lt hF_toReal_pos))
      · have hle_opt : p * (F (Ici p)).toReal ≤ opt vbar F := by
          unfold opt
          exact le_ciSup (opt_bddAbove hvbar) ⟨p, hp⟩
        have hopt_pos : 0 < opt vbar F :=
          lt_of_lt_of_le (mul_pos hp_pos hF_toReal_pos) hle_opt
        have hCR_F : ((r : ℝ) : EReal) ≤
            ((rev v x F : ℝ) : EReal) / ((opt vbar F : ℝ) : EReal) :=
          hCR.trans ((iInf₂_le F hF).trans (iInf_le _ hopt_pos))
        rw [← EReal.coe_div, EReal.coe_le_coe_iff] at hCR_F
        have hmul : r * opt vbar F ≤ rev v x F := (le_div_iff₀ hopt_pos).mp hCR_F
        rw [le_div_iff₀ hF_toReal_pos]
        calc r * p * (F (Ici p)).toReal
            = r * (p * (F (Ici p)).toReal) := by ring
          _ ≤ r * opt vbar F := mul_le_mul_of_nonneg_left hle_opt (le_of_lt hr_pos)
          _ ≤ rev v x F := hmul
  · intro hnat
    unfold CR
    refine le_iInf₂ fun F hF => le_iInf fun hopt_pos => ?_
    have hprob : IsProbabilityMeasure F := hF.1
    have hrev_nn : 0 ≤ rev v x F := rev_nonneg hv_range hx F
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    rcases le_or_gt r 0 with hr_le | hr_pos
    · exact le_trans hr_le (div_nonneg hrev_nn (le_of_lt hopt_pos))
    · rw [le_div_iff₀ hopt_pos, ← le_div_iff₀' hr_pos]
      unfold opt
      have : Nonempty (Icc (0 : ℝ) vbar) := ⟨⟨0, le_refl 0, hvbar⟩⟩
      refine ciSup_le fun p => ?_
      rw [le_div_iff₀' hr_pos]
      rcases eq_zero_or_pos (F (Ici (p : ℝ))) with hzero | hpos
      · rw [hzero, ENNReal.toReal_zero, mul_zero, mul_zero]
        exact hrev_nn
      · have hF_toReal_pos : 0 < (F (Ici (p : ℝ))).toReal :=
          ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top F (Ici (p : ℝ)))
        have h1 : ((r * (p : ℝ) : ℝ) : EReal) ≤
            ((rev v x F : ℝ) : EReal) / (((F (Ici (p : ℝ))).toReal : ℝ) : EReal) :=
          (hnat p p.2).trans ((iInf₂_le F hF).trans (iInf_le _ hpos))
        rw [← EReal.coe_div, EReal.coe_le_coe_iff] at h1
        have h2 := (le_div_iff₀ hF_toReal_pos).mp h1
        linarith

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ r : ℝ, ((r : ℝ) : EReal) < a → ((r : ℝ) : EReal) ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases b with
    | top => exact le_refl ⊤
    | bot => exact absurd (h 0 (EReal.coe_lt_top 0)) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe c =>
      have h1 := EReal.coe_le_coe_iff.mp (h (c + 1) (EReal.coe_lt_top _))
      linarith
  | coe x =>
    cases b with
    | top => exact le_top
    | bot =>
      exact absurd (h (x - 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.bot_lt_coe _))
    | coe y =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have h1 := EReal.coe_le_coe_iff.mp (h ((x + y) / 2) (EReal.coe_lt_coe_iff.mpr (by linarith)))
      linarith

theorem solution (vbar : ℝ) {K : ℕ} (phi : Fin K → ℝ → ℝ) (hA : Assumption1 vbar phi)
    (hCQ : ConstraintQualification vbar phi) (n : ℕ) (hn : 1 ≤ n) :
    (∀ v x : Fin n → ℝ, Monotone v → (∀ i, v i ∈ Icc 0 vbar) → x ∈ stdSimplex ℝ (Fin n) →
      CR vbar phi v x = value3 vbar phi v x) ∧
    (⨆ (v : Fin n → ℝ) (x : Fin n → ℝ)
        (_ : Monotone v ∧ (∀ i, v i ∈ Icc 0 vbar) ∧ x ∈ stdSimplex ℝ (Fin n)),
        CR vbar phi v x) =
      ⨆ (v : Fin n → ℝ) (x : Fin n → ℝ)
        (_ : Monotone v ∧ (∀ i, v i ∈ Icc 0 vbar) ∧ x ∈ stdSimplex ℝ (Fin n)),
        value3 vbar phi v x := by
  have hpart1 : ∀ v x : Fin n → ℝ, Monotone v → (∀ i, v i ∈ Icc 0 vbar) →
      x ∈ stdSimplex ℝ (Fin n) → CR vbar phi v x = value3 vbar phi v x := by
    intro v x hv_mono hv_range hx
    have hvbar : 0 ≤ vbar := by
      have h0 := hv_range ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
      exact le_trans h0.1 h0.2
    have hnat_eq_dual : ∀ p ∈ Icc 0 vbar,
        natureValue vbar phi v x p = pointwiseDualValue vbar phi v x p := by
      intro p hp
      rw [prop_1_homogenization vbar phi v x hv_mono hv_range hx p hp,
          prop_1_pointwise_duality vbar phi hA hCQ v x hv_mono hv_range hx p hp]
    apply le_antisymm
    · -- CR ≤ value3
      refine ereal_le_of_forall_coe_lt fun r hr => ?_
      -- Pick r' > r with (r' : EReal) ≤ CR
      have hr'_ex : ∃ r' : ℝ, r < r' ∧ ((r' : ℝ) : EReal) ≤ CR vbar phi v x := by
        cases hCR : CR vbar phi v x with
        | bot => rw [hCR] at hr; exact absurd hr (not_lt_bot)
        | top => exact ⟨r + 1, by linarith, le_top⟩
        | coe c =>
          rw [hCR] at hr
          have hrc : r < c := EReal.coe_lt_coe_iff.mp hr
          exact ⟨(r + c) / 2, by linarith, EReal.coe_le_coe_iff.mpr (by linarith)⟩
      rcases hr'_ex with ⟨r', hrr', hr'_le⟩
      have hnat_r' := (coe_le_CR_iff hvbar hv_range hx r').mp hr'_le
      have hex_p : ∀ p : ℝ, p ∈ Ioc 0 vbar →
          ∃ lam_p : Fin K → ℝ, (∀ k, 0 ≤ lam_p k) ∧
            (∀ w ∈ Ico 0 p, ∑ k, phi k w * lam_p k ≤ pay v x w) ∧
            (∀ w ∈ Icc p vbar, r * p + ∑ k, phi k w * lam_p k ≤ pay v x w) := by
        intro p hp
        have hp_Icc : p ∈ Icc 0 vbar := ⟨le_of_lt hp.1, hp.2⟩
        have hlt : ((r * p : ℝ) : EReal) < pointwiseDualValue vbar phi v x p := by
          rw [← hnat_eq_dual p hp_Icc]
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_right hrr' hp.1))
            (hnat_r' p hp_Icc)
        unfold pointwiseDualValue at hlt
        simp only [lt_iSup_iff] at hlt
        rcases hlt with ⟨lam0, lam_p, ⟨hnn, hlo, hhi⟩, hlam0_gt⟩
        have hlam0_gt' : r * p < lam0 := EReal.coe_lt_coe_iff.mp hlam0_gt
        refine ⟨lam_p, hnn, hlo, fun w hw => ?_⟩
        linarith [hhi w hw]
      classical
      let lam : ℝ → Fin K → ℝ := fun p =>
        if hp : p ∈ Ioc 0 vbar then (hex_p p hp).choose else fun _ => 0
      have hfeas3 : Feasible3 vbar phi v x r lam := by
        refine ⟨fun p k => ?_, fun p hp => ?_⟩
        · dsimp only [lam]
          split_ifs with hp'
          · exact (hex_p p hp').choose_spec.1 k
          · exact le_refl 0
        · rcases eq_or_lt_of_le hp.1 with hp0 | hp_pos
          · subst hp0
            have hnot : ¬ ((0 : ℝ) ∈ Ioc 0 vbar) := fun h => lt_irrefl 0 h.1
            dsimp only [lam]
            rw [dif_neg hnot]
            refine ⟨fun w hw => absurd hw.2 (not_lt_of_ge hw.1), fun w _ => ?_⟩
            simp [pay_nonneg hv_range hx w]
          · have hp_Ioc : p ∈ Ioc 0 vbar := ⟨hp_pos, hp.2⟩
            dsimp only [lam]
            rw [dif_pos hp_Ioc]
            exact ⟨(hex_p p hp_Ioc).choose_spec.2.1, (hex_p p hp_Ioc).choose_spec.2.2⟩
      unfold value3
      exact le_iSup_of_le r (le_iSup_of_le lam (le_iSup_of_le hfeas3 (le_refl _)))
    · -- value3 ≤ CR
      unfold value3
      refine iSup_le fun r => iSup_le fun lam => iSup_le fun hfeas => ?_
      rw [coe_le_CR_iff hvbar hv_range hx r]
      intro p hp
      rw [hnat_eq_dual p hp]
      unfold pointwiseDualValue
      have hdual_feas : (∀ k, 0 ≤ lam p k) ∧
          (∀ w ∈ Ico 0 p, ∑ k, phi k w * lam p k ≤ pay v x w) ∧
          (∀ w ∈ Icc p vbar, r * p + ∑ k, phi k w * lam p k ≤ pay v x w) :=
        ⟨hfeas.1 p, (hfeas.2 p hp).1, (hfeas.2 p hp).2⟩
      exact le_iSup_of_le (r * p) (le_iSup_of_le (lam p) (le_iSup_of_le hdual_feas (le_refl _)))
  refine ⟨hpart1, ?_⟩
  refine iSup_congr fun v => iSup_congr fun x => iSup_congr fun h => ?_
  exact hpart1 v x h.1 h.2.1 h.2.2
