-- Prove2me | solution 1 for CSSNearGV.Amplification.threshold_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:13:06.845752+00:00
-- url     : https://prove2.me/submissions/5410bcec-9d43-46f4-9c61-7196464d37ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_98.Def_CSSNearGV_Amplification_Estimates
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Theorems.hex_f8.hex_7b.Thm_CSSNearGV_Amplification_outer_facts
import Theorems.hex_02.hex_79.Thm_CSSNearGV_Amplification_accumulation_facts

section
open scoped BigOperators
noncomputable section

namespace CSSNearGV.Amplification.Dev

theorem entropy_eq (p : ℝ) : entropy p = Real.binEntropy p / Real.log 2 := by
  unfold entropy WildeQIT.binaryEntropy Real.binEntropy
  simp only [Real.logb, Real.log_inv]
  ring

theorem entropy_cont : Continuous entropy := by
  have : entropy = fun p => Real.binEntropy p / Real.log 2 := funext entropy_eq
  rw [this]
  exact Real.binEntropy_continuous.div_const _

theorem entropy_strictMonoOn : StrictMonoOn entropy (Set.Icc (0:ℝ) 2⁻¹) := by
  have : entropy = fun p => Real.binEntropy p / Real.log 2 := funext entropy_eq
  rw [this]
  intro a ha b hb hab
  have := Real.binEntropy_strictMonoOn ha hb hab
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_lt_div_of_pos_right this h2

theorem entropy_zero : entropy 0 = 0 := by simp [entropy_eq]
theorem entropy_half : entropy (1/2) = 1 := by
  rw [entropy_eq]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [one_div, Real.binEntropy_eq_log_two.2 rfl]
  field_simp

theorem gv_facts (s : ℕ) (hs : 2 ≤ s) :
    gv s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropy (gv s) = 1 / (s : ℝ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), entropy t = 1 / (s : ℝ) → t = gv s) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : (0:ℝ) < 1 / s := by positivity
  have hle : 1 / (s:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  -- existence
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), entropy t = 1 / (s : ℝ) := by
    have := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num) entropy_cont.continuousOn
    have h1 : 1 / (s:ℝ) ∈ Set.Icc (entropy 0) (entropy (1/2)) := by
      rw [entropy_zero, entropy_half]; exact ⟨hpos.le, hle⟩
    exact this h1
  have huniq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), entropy t = 1 / (s : ℝ) →
      ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), entropy u = 1 / (s : ℝ) → t = u := by
    intro t ht he u hu hue
    have := entropy_strictMonoOn.injOn
      (by simpa [one_div] using ht) (by simpa [one_div] using hu) (he.trans hue.symm)
    exact this
  obtain ⟨t0, ht0, he0⟩ := hex
  have hset : {δ : ℝ | δ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropy δ = 1 / (s : ℝ)} = {t0} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hue⟩; exact (huniq t0 ht0 he0 u hu hue).symm
    · rintro rfl; exact ⟨ht0, he0⟩
  have hg : gv s = t0 := by unfold gv; rw [hset]; simp
  rw [hg]
  exact ⟨ht0, he0, fun t ht he => huniq t ht he t0 ht0 he0⟩

end CSSNearGV.Amplification.Dev
end
end

section
open scoped BigOperators
noncomputable section

namespace CSSNearGV.Amplification

theorem Dev.domainA_lambda (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : domainA (lambda γ) γ := by
  unfold domainA lambda
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith [sq_nonneg (1 - γ)]⟩

theorem Dev.entropy_le_one (x : ℝ) : entropy x ≤ 1 := by
  rw [Dev.entropy_eq, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

theorem Dev.phi_le_one (s : ℕ) (hs : 2 ≤ s) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : phi s γ ≤ 1 := by
  unfold phi
  refine le_trans (min_le_left _ _) ?_
  have hs' : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have : Real.logb 2 ((1 + (1 - 2 * γ) ^ s) / 2) ≤ 0 := by
    apply Real.logb_nonpos (by norm_num)
    · have : 0 < (1 - 2 * γ) ^ s + 1 ∨ True := Or.inr trivial
      have hp : 0 ≤ 1 + (1 - 2 * γ) ^ s := by
        have : (-1:ℝ) ≤ 1 - 2 * γ := by linarith
        have : |1 - 2 * γ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have := abs_pow (1 - 2 * γ) s
        have h3 : |(1 - 2 * γ) ^ s| ≤ 1 := by rw [this]; exact pow_le_one₀ (abs_nonneg _) ‹_›
        have := neg_abs_le ((1 - 2 * γ) ^ s)
        linarith
      linarith
    · have : |1 - 2 * γ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have := abs_pow (1 - 2 * γ) s
      have h3 : |(1 - 2 * γ) ^ s| ≤ 1 := by rw [this]; exact pow_le_one₀ (abs_nonneg _) ‹_›
      have := le_abs_self ((1 - 2 * γ) ^ s)
      linarith
  have h2 : (1 / (s:ℝ)) * Real.logb 2 ((1 + (1 - 2 * γ) ^ s) / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  have := Dev.entropy_le_one γ
  linarith

theorem Dev.shape_le_one (s : ℕ) (hs : 2 ≤ s) :
    ∀ m : ℕ, ∀ γ ∈ Set.Icc (0:ℝ) 1, shapeA s m γ ≤ 1 := by
  intro m
  induction m with
  | zero => intro γ hγ; exact Dev.phi_le_one s hs γ hγ.1 hγ.2
  | succ m ih =>
    intro γ hγ
    show sSup _ ≤ 1
    apply csSup_le
    · exact ⟨_, Dev.domainA_lambda γ hγ.1 hγ.2 |> fun h => ⟨lambda γ, h, rfl⟩⟩
    · rintro v ⟨α, hα, rfl⟩
      have h1 := ih α ⟨hα.1, hα.2.1⟩
      have h2 := (accumulation_facts.1 α γ hα).1
      linarith

theorem Dev.shape_lower (s : ℕ) (hs : 2 ≤ s) (hphi : ∀ γ ∈ Set.Icc (0 : ℝ) 1, entropy γ - 1 / (s : ℝ) ≤ phi s γ) :
    ∀ m : ℕ, ∀ γ ∈ Set.Ioo (0:ℝ) 1, entropy γ - 1 / (s : ℝ) ≤ shapeA s m γ := by
  intro m
  induction m with
  | zero => intro γ hγ; exact hphi γ ⟨hγ.1.le, hγ.2.le⟩
  | succ m ih =>
    intro γ hγ
    have hd := Dev.domainA_lambda γ hγ.1.le hγ.2.le
    have hlam : lambda γ ∈ Set.Ioo (0:ℝ) 1 := by
      unfold lambda; constructor <;> nlinarith [hγ.1, hγ.2]
    have hb : BddAbove {v | ∃ α, domainA α γ ∧ v = shapeA s m α + fA α γ} := by
      refine ⟨1, ?_⟩
      rintro v ⟨α, hα, rfl⟩
      have h1 := Dev.shape_le_one s hs m α ⟨hα.1, hα.2.1⟩
      have h2 := (accumulation_facts.1 α γ hα).1
      linarith
    have hle := le_csSup hb ⟨lambda γ, hd, rfl⟩
    have h3 := (accumulation_facts.2.2.2.2 γ hγ).2.2
    have h4 := ih (lambda γ) hlam
    show _ ≤ sSup _
    linarith

theorem chk_threshold_upper (s : ℕ) (hs : 2 ≤ s) (he : Even s) (m : ℕ) : delta s m ≤ gv s := by
  obtain ⟨h1, h2, h3⟩ := Dev.gv_facts s hs
  obtain ⟨-, -, -, -, -, -, -, -, -, hlast⟩ := outer_facts s hs he
  have hL := Dev.shape_lower s hs hlast m
  by_contra hcon
  push_neg at hcon
  have hne : (zeroInterval s m).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : delta s m = 0 := by unfold delta; rw [hemp]; simp
    linarith [h1.1]
  obtain ⟨δ, hδ, hgδ⟩ := exists_lt_of_lt_csSup hne hcon
  have hpos : 0 < gv s := by
    rcases h1.1.eq_or_lt with h | h
    · exfalso
      have : entropy (gv s) = 0 := by rw [← h]; exact Dev.entropy_zero
      rw [h2] at this
      have : (0:ℝ) < 1 / s := by
        have : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
        positivity
      linarith
    · exact h
  have hδ1 := hδ.2.1
  have hle := hδ.2.2 δ ⟨hδ.1, le_rfl⟩
  have hlow := hL δ ⟨by linarith, by linarith⟩
  have hmono : entropy (gv s) < entropy δ :=
    Dev.entropy_strictMonoOn ⟨h1.1, by simpa using h1.2⟩ ⟨hδ.1, by simpa using hδ1.le⟩ hgδ
  rw [h2] at hmono
  linarith

end CSSNearGV.Amplification
end
end

theorem solution : type_of% @CSSNearGV.Amplification.chk_threshold_upper := @CSSNearGV.Amplification.chk_threshold_upper
