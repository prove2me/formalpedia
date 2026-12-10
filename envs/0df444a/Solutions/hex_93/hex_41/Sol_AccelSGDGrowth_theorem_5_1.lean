-- Prove2me | solution 1 for AccelSGDGrowth.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:57:47.383469+00:00
-- url     : https://prove2.me/submissions/da318393-f325-4ea0-90bf-52306076f5a0

import Mathlib
import Definitions.hex_ae.hex_aa.Def_AccelSGDGrowth_TailDAMSetting
import Definitions.hex_78.hex_8a.Def_AccelSGDGrowth_tailAverage
import Theorems.hex_5f.hex_66.Thm_AccelSGDGrowth_theorem_4_1
import Theorems.hex_5e.hex_fa.Thm_AccelSGDGrowth_recursion_theorem_5_1
import Theorems.hex_03.hex_63.Thm_AccelSGDGrowth_proposition_5_1
import Theorems.hex_55.hex_fc.Thm_AccelSGDGrowth_moment_bounds_schedule
import Theorems.hex_83.hex_50.Thm_AccelSGDGrowth_jensen_theorem_5_1

namespace AccelSGDGrowthThm51

open MeasureTheory AccelSGDGrowth

universe u

private lemma rate_c_eq {m L δ : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) :
    Real.sqrt (m * L) / (2 * L * (1 + δ)) = 1 / (2 * (1 + δ) * Real.sqrt (L / m)) := by
  have hL : 0 < L := hm.trans_le hmL
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h1 : Real.sqrt (m * L) = Real.sqrt m * Real.sqrt L := Real.sqrt_mul hm.le L
  have h2 : Real.sqrt (L / m) = Real.sqrt L / Real.sqrt m := Real.sqrt_div hL.le m
  have hLsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL.le).symm
  rw [h1, h2]
  have hd : 2 * (1 + δ) ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc Real.sqrt m * Real.sqrt L * (2 * (1 + δ) * (Real.sqrt L / Real.sqrt m))
      = 2 * (1 + δ) * (Real.sqrt L * Real.sqrt L) * (Real.sqrt m / Real.sqrt m) := by ring
    _ = 2 * (1 + δ) * L * 1 := by rw [← hLsq, div_self hsm.ne']
    _ = 1 * (2 * L * (1 + δ)) := by ring

private lemma gap_one_bound {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 α : ℝ} (hm : 0 < m) (hmL : m ≤ L) {a η : ℕ → ℝ}
    {x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hset : TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar) :
    ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) 1) - f xstar) ∂μ ≤
      1 / (2 * m) * ∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ := by
  have hj := jensen_theorem_5_1 hm hmL hset hxstar 1 le_rfl
  have hle := hj.1.trans hj.2
  have hW1 : totalWeight (2 * L * (1 + δ)) α 1 = 1 := by
    unfold totalWeight scheduleW
    simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exfalso; exact h2 (not_lt.mp h1)
  have hw1 : scheduleW (2 * L * (1 + δ)) α 1 1 = 1 := by
    unfold scheduleW
    simp only [↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exfalso; exact h2 (not_lt.mp h1)
  simpa [hW1, hw1] using hle

private lemma scheduleW_phase1 {γ₄ α : ℝ} {k : ℕ} (hk : 1 ≤ k) (hαk : α * (k : ℝ) < γ₄) :
    totalWeight γ₄ α k = 1 ∧
    ∀ s : ℕ → ℝ, ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t = s k := by
  have hW_eq : ∀ t, scheduleW γ₄ α k t = if t = k then 1 else 0 := fun t => by
    unfold scheduleW; rw [if_pos hαk]
  constructor
  · unfold totalWeight
    simp_rw [hW_eq]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 k) k, if_pos (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)]
  · intro s
    simp_rw [hW_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 k) k, if_pos (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)]

private lemma scheduleW_phase2 {γ₄ α : ℝ} (hγ₄ : 0 < γ₄) (hα : 0 < α) {k : ℕ}
    (hge : γ₄ ≤ α * (k : ℝ)) :
    totalWeight γ₄ α k = (k : ℝ) - (⌈γ₄ / α⌉₊ : ℝ) + 1 ∧
    ∀ s : ℕ → ℝ, ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t =
      ∑ t ∈ Finset.Icc ⌈γ₄ / α⌉₊ k, s t := by
  set k₀ : ℕ := ⌈γ₄ / α⌉₊
  have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (div_pos hγ₄ hα)
  have hge_iff : ∀ t : ℕ, γ₄ ≤ α * (t : ℝ) ↔ k₀ ≤ t := fun t => by
    rw [show k₀ = ⌈γ₄ / α⌉₊ from rfl, Nat.ceil_le, div_le_iff₀ hα, mul_comm]
  have hk₀k : k₀ ≤ k := (hge_iff k).mp hge
  have hW_eq : ∀ t, scheduleW γ₄ α k t = if k₀ ≤ t then 1 else 0 := fun t => by
    unfold scheduleW
    rw [if_neg (not_lt.mpr hge)]
    by_cases ht : k₀ ≤ t
    · rw [if_pos ((hge_iff t).mpr ht), if_pos ht]
    · rw [if_neg (mt (hge_iff t).mp ht), if_neg ht]
  have hfilt : (Finset.Icc 1 k).filter (fun t => k₀ ≤ t) = Finset.Icc k₀ k := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  constructor
  · unfold totalWeight
    simp_rw [hW_eq]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    have : (k + 1 - k₀ : ℕ) = (k - k₀) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_sub hk₀k, Nat.cast_one]
  · intro s
    simp_rw [hW_eq, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, hfilt]

private lemma clauseA :
    ∀ m L δ : ℝ, 0 < m → m ≤ L → 0 ≤ δ →
      ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (α : ℝ) (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ →
        ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (sig2 : ℝ) (a η : ℕ → ℝ)
          (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
        TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
        ∀ k : ℕ, 1 ≤ k → α * (k : ℝ) < 2 * L * (1 + δ) →
          ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
            C₁ * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) *
                Real.exp (-(1 / (2 * (1 + δ) * Real.sqrt (L / m)) * (k : ℝ))) +
              sig2 / (α * (k : ℝ))) := by
    intro m L δ hm hmL hδ
    have hL : 0 < L := hm.trans_le hmL
    set γ₁ : ℝ := Real.sqrt (m * L)
    set γ₄ : ℝ := 2 * L * (1 + δ)
    set c : ℝ := 1 / (2 * (1 + δ) * Real.sqrt (L / m))
    have hγ₁ : 0 < γ₁ := Real.sqrt_pos.mpr (mul_pos hm hL)
    have hγ₄ : 0 < γ₄ := by positivity
    have hγ₁₄ : γ₁ ≤ γ₄ := by
      have hsq : γ₁ ≤ L := by
        calc γ₁ ≤ Real.sqrt (L * L) := Real.sqrt_le_sqrt (by nlinarith)
          _ = L := Real.sqrt_mul_self hL.le
      nlinarith
    have hc_eq : γ₁ / γ₄ = c := rate_c_eq hm hmL hδ
    set KD : ℝ := (1 + δ) * L / (2 * γ₄ ^ 2) + (1 + δ) / (2 * m)
    set KS : ℝ := L / (2 * γ₄ ^ 2) + 1 / (2 * m)
    set C₁ : ℝ := max (Real.exp c / (2 * m))
      (max (γ₄ / m * (KD * Real.exp c)) (γ₄ / m * (KS * γ₄ + L / γ₁)))
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C₁, hC₁_pos, ?_⟩
    intro α d Ω mΩ μ _ 𝒢 f sig2 a η x y z g xstar hset hxstar k hk hαk
    have ⟨hf, _, hsig, hα, ha, hrun, hgrowth, hx1, hx1int, hη_eq, hratio⟩ := hset
    set D0 : ℝ := ∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ
    have hD0_nn : 0 ≤ D0 := integral_nonneg fun ω => sq_nonneg _
    have hsig_div_nn : 0 ≤ sig2 / (α * (k : ℝ)) := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hg1 := gap_one_bound hm hmL hset hxstar
      have h1 : 1 / (2 * m) * D0 = (Real.exp c / (2 * m)) * (D0 * Real.exp (-(c * (1 : ℕ)))) := by
        simp only [Nat.cast_one, mul_one]
        have hex : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc 1 / (2 * m) * D0 = 1 / (2 * m) * D0 * 1 := (mul_one _).symm
          _ = 1 / (2 * m) * D0 * (Real.exp c * Real.exp (-c)) := by rw [hex]
          _ = Real.exp c / (2 * m) * (D0 * Real.exp (-c)) := by ring
      have hC1_ge : Real.exp c / (2 * m) ≤ C₁ := le_max_left _ _
      have hterm_nn : 0 ≤ D0 * Real.exp (-(c * ((1 : ℕ) : ℝ))) := mul_nonneg hD0_nn (Real.exp_pos _).le
      calc ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) 1) - f xstar) ∂μ
          ≤ 1 / (2 * m) * D0 := hg1
        _ = (Real.exp c / (2 * m)) * (D0 * Real.exp (-(c * ((1 : ℕ) : ℝ)))) := h1
        _ ≤ C₁ * (D0 * Real.exp (-(c * ((1 : ℕ) : ℝ)))) := mul_le_mul_of_nonneg_right hC1_ge hterm_nn
        _ ≤ C₁ * (D0 * Real.exp (-(c * ((1 : ℕ) : ℝ))) + sig2 / (α * ((1 : ℕ) : ℝ))) := by
            nlinarith [hC₁_pos, hsig_div_nn]
    · set e : ℕ → ℝ := fun t =>
        ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar t ∂μ
      set s : ℕ → ℝ := fun t => ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂μ
      have he2 : e 2 ≤ KD * D0 + KS * sig2 := by
        have h41 := theorem_4_1 hm hmL hδ hsig hf a η ha x y z g hrun hgrowth hx1 hx1int hxstar 1 le_rfl
        have hA0 : cumWeight a 0 = 0 := by unfold cumWeight; simp
        have hA1 : cumWeight a 1 = a 1 := by unfold cumWeight; simp
        have ha1 : 0 < a 1 := ha 1 le_rfl
        have hα1 : α * ((1 : ℕ) : ℝ) < γ₄ := by
          have hk1_le : ((1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          nlinarith
        have hη1 : η 1 = 1 / γ₄ := by
          rw [hη_eq 1 le_rfl]; unfold scheduleR; rw [if_pos hα1]
        rw [Nat.sub_self, hA0, zero_div, zero_mul, hA1, hη1] at h41
        have ha1_sq : a 1 ^ 2 / (2 * a 1 ^ 2 * m) = 1 / (2 * m) := by field_simp [ha1.ne', hm.ne']
        have hda1_sq : (1 + δ) * a 1 ^ 2 / (2 * a 1 ^ 2 * m) = (1 + δ) / (2 * m) := by
          field_simp [ha1.ne', hm.ne']
        rw [ha1_sq, hda1_sq] at h41
        have h1 : (1 + δ) * L * (1 / γ₄) ^ 2 / 2 = (1 + δ) * L / (2 * γ₄ ^ 2) := by
          field_simp [hγ₄.ne']
        have h2 : L * (1 / γ₄) ^ 2 / 2 = L / (2 * γ₄ ^ 2) := by
          field_simp [hγ₄.ne']
        rw [h1, h2] at h41
        have hη1_pos : 0 ≤ 1 / γ₄ := by positivity
        nlinarith [h41, hD0_nn]
      have hprop := proposition_5_1.1 γ₁ (1 / 2) (L * sig2) γ₄ α e s 2 k hγ₁ hγ₁₄
        (by norm_num) (by positivity) hα (by omega) hk2 hαk
        (fun t ht _ => (recursion_theorem_5_1 hm hmL hδ hsig hf a η ha hratio x y z g hrun
          hgrowth hx1 hx1int hxstar t ht).2.2)
        (fun t _ _ => integral_nonneg fun ω => sq_nonneg _)
        (fun t ht1 ht2 => by
          have hαt : α * (t : ℝ) < γ₄ := by
            have htk : (t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ht2
            nlinarith
          have hηt : η t = 1 / γ₄ := by
            rw [hη_eq t (by omega)]; unfold scheduleR; rw [if_pos hαt]
          have hrec := (recursion_theorem_5_1 hm hmL hδ hsig hf a η ha hratio x y z g hrun
            hgrowth hx1 hx1int hxstar t ht1).2.1 (by
              rw [hηt]; exact le_of_eq (by dsimp only [γ₄]; ring))
          rw [hηt] at hrec
          have h1 : 1 / γ₄ / 2 = 1 / 2 * (1 / γ₄) := by ring
          have h2 : L * (1 / γ₄) ^ 2 * sig2 = L * sig2 * (1 / γ₄) ^ 2 := by ring
          linarith)
      have hsk := hprop.2
      have hcast_k : ((k - 2 + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have : k - 2 + 1 = k - 1 := by omega
        rw [this, Nat.cast_sub hk, Nat.cast_one]
      rw [hcast_k] at hsk
      have hexp_split : Real.exp (-(γ₁ * ((k : ℝ) - 1) / γ₄)) =
          Real.exp c * Real.exp (-(c * (k : ℝ))) := by
        rw [← Real.exp_add]; congr 1
        have : γ₁ * ((k : ℝ) - 1) / γ₄ = (γ₁ / γ₄) * ((k : ℝ) - 1) := by ring
        rw [this, hc_eq]; ring
      rw [hexp_split] at hsk
      have hj := jensen_theorem_5_1 hm hmL hset hxstar k hk
      obtain ⟨hWk, hsumW⟩ := scheduleW_phase1 hk hαk
      have hgap_le : ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) ∂μ ≤
          γ₄ / m * (1 / 2 / γ₄ * s k) := by
        have h1 := hj.1.trans hj.2
        rw [hWk, hsumW] at h1
        have h2 : 1 / (2 * m * 1) * s k = γ₄ / m * (1 / 2 / γ₄ * s k) := by
          field_simp [hm.ne', hγ₄.ne']
        linarith
      have hsig_le : sig2 ≤ γ₄ * (sig2 / (α * (k : ℝ))) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hαk_pos : 0 < α * (k : ℝ) := mul_pos hα hk_pos
        rw [mul_div_assoc', le_div_iff₀ hαk_pos]
        nlinarith [hsig, hαk]
      have hexp_le1 : Real.exp (-(c * (k : ℝ))) * Real.exp c ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have hc_pos : 0 < c := by dsimp only [c]; positivity
        have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith only [hc_pos, hk1_r]
      have he2_exp : e 2 * (Real.exp c * Real.exp (-(c * (k : ℝ)))) ≤
          (KD * Real.exp c) * (D0 * Real.exp (-(c * (k : ℝ)))) +
            (KS * γ₄) * (sig2 / (α * (k : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right he2 (by positivity : 0 ≤ Real.exp c * Real.exp (-(c * (k : ℝ))))
        have hKS_nn : 0 ≤ KS := by dsimp only [KS]; positivity
        have h2 : KS * sig2 * (Real.exp c * Real.exp (-(c * (k : ℝ)))) ≤ KS * sig2 := by
          have hnn : 0 ≤ KS * sig2 := mul_nonneg hKS_nn hsig
          have hexp_le1' : Real.exp c * Real.exp (-(c * (k : ℝ))) ≤ 1 := by
            linarith only [hexp_le1, mul_comm (Real.exp c) (Real.exp (-(c * (k : ℝ))))]
          nlinarith only [hnn, hexp_le1']
        have h3 : KS * sig2 ≤ (KS * γ₄) * (sig2 / (α * (k : ℝ))) := by
          calc KS * sig2 ≤ KS * (γ₄ * (sig2 / (α * (k : ℝ)))) :=
                mul_le_mul_of_nonneg_left hsig_le hKS_nn
            _ = (KS * γ₄) * (sig2 / (α * (k : ℝ))) := by ring
        have hmul_eq : (KD * D0 + KS * sig2) * (Real.exp c * Real.exp (-(c * (k : ℝ)))) =
            (KD * Real.exp c) * (D0 * Real.exp (-(c * (k : ℝ)))) +
              KS * sig2 * (Real.exp c * Real.exp (-(c * (k : ℝ)))) := by ring
        linarith only [hmul, hmul_eq, h2, h3]
      have hnoise : L * sig2 / (γ₁ * α * (k : ℝ)) = (L / γ₁) * (sig2 / (α * (k : ℝ))) := by ring
      have hcomb : 1 / 2 / γ₄ * s k ≤
          (KD * Real.exp c) * (D0 * Real.exp (-(c * (k : ℝ)))) +
            (KS * γ₄ + L / γ₁) * (sig2 / (α * (k : ℝ))) := by
        have hdist : (KS * γ₄) * (sig2 / (α * (k : ℝ))) + (L / γ₁) * (sig2 / (α * (k : ℝ))) =
            (KS * γ₄ + L / γ₁) * (sig2 / (α * (k : ℝ))) := by ring
        linarith only [hsk, he2_exp, hnoise, hdist]
      have hmul_γm := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ γ₄ / m by positivity)
      have hC1_D : γ₄ / m * (KD * Real.exp c) ≤ C₁ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hC1_S : γ₄ / m * (KS * γ₄ + L / γ₁) ≤ C₁ :=
        (le_max_right _ _).trans (le_max_right _ _)
      have htermD_nn : 0 ≤ D0 * Real.exp (-(c * (k : ℝ))) := mul_nonneg hD0_nn (Real.exp_pos _).le
      calc ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) ∂μ
          ≤ γ₄ / m * (1 / 2 / γ₄ * s k) := hgap_le
        _ ≤ γ₄ / m * ((KD * Real.exp c) * (D0 * Real.exp (-(c * (k : ℝ)))) +
              (KS * γ₄ + L / γ₁) * (sig2 / (α * (k : ℝ)))) := hmul_γm
        _ = (γ₄ / m * (KD * Real.exp c)) * (D0 * Real.exp (-(c * (k : ℝ)))) +
              (γ₄ / m * (KS * γ₄ + L / γ₁)) * (sig2 / (α * (k : ℝ))) := by ring
        _ ≤ C₁ * (D0 * Real.exp (-(c * (k : ℝ)))) + C₁ * (sig2 / (α * (k : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_right hC1_D htermD_nn)
              (mul_le_mul_of_nonneg_right hC1_S hsig_div_nn)
        _ = C₁ * (D0 * Real.exp (-(c * (k : ℝ))) + sig2 / (α * (k : ℝ))) := by ring

private lemma clauseB :
      ∀ m L δ α : ℝ, 0 < m → m ≤ L → 0 ≤ δ → 0 < α →
      ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ →
        ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (sig2 : ℝ) (a η : ℕ → ℝ)
          (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
        TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
        ∀ k : ℕ, 1 ≤ k → 2 * L * (1 + δ) ≤ α * (k : ℝ) →
          ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
            C₂ * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2 * Real.log k) / (k : ℝ) := by
    intro m L δ α hm hmL hδ hα
    have hL : 0 < L := hm.trans_le hmL
    set γ₁ : ℝ := Real.sqrt (m * L)
    set γ₄ : ℝ := 2 * L * (1 + δ)
    have hγ₁ : 0 < γ₁ := Real.sqrt_pos.mpr (mul_pos hm hL)
    have hγ₄ : 0 < γ₄ := by positivity
    obtain ⟨B, hB⟩ := moment_bounds_schedule m L δ α hm hmL hδ hα
    set k₀ : ℕ := ⌈γ₄ / α⌉₊
    set K : ℕ := max 2 (max k₀ ⌈γ₄ / γ₁⌉₊)
    set K₁ : ℕ := max 2 (max (2 * k₀) K)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set invL2 : ℝ := max 1 (1 / Real.log 2)
    have hinvL2_pos : 0 < invL2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set Bsum : ℝ := ∑ t ∈ Finset.Icc 1 K₁, max (B t) 0
    have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun t _ => le_max_right _ _
    set BK1 : ℝ := max (B (K - 1)) 0
    have hBK1_nn : 0 ≤ BK1 := le_max_right _ _
    set C_small : ℝ := (K₁ : ℝ) / (2 * m) * Bsum * invL2
    set C_tail_D : ℝ := (1 / m) * (Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * invL2
    set C_tail_S : ℝ := (1 / m) * (2 * L / γ₁ * (1 + 1 / Real.log 2))
    set C₂ : ℝ := max 1 (max (1 / (2 * m)) (max C_small (C_tail_D + C_tail_S)))
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C₂, hC₂_pos, ?_⟩
    intro d Ω mΩ μ _ 𝒢 f sig2 a η x y z g xstar hset hxstar k hk hge
    have ⟨hf, _, hsig, _, ha, hrun, hgrowth, hx1, hx1int, hη_eq, hratio⟩ := hset
    set D0 : ℝ := ∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ
    have hD0_nn : 0 ≤ D0 := integral_nonneg fun ω => sq_nonneg _
    have hD0s_nn : 0 ≤ D0 + sig2 := add_nonneg hD0_nn hsig
    have hB_run := hB d Ω mΩ μ ‹_› 𝒢 f sig2 a η x y z g xstar hset hxstar
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hg1 := gap_one_bound hm hmL hset hxstar
      have hC2_ge : 1 / (2 * m) ≤ C₂ := (le_max_left _ _).trans (le_max_right _ _)
      simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, div_one]
      exact hg1.trans (mul_le_mul_of_nonneg_right hC2_ge hD0_nn)
    · have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
      have hlogk_pos : 0 < Real.log (k : ℝ) := hlog2.trans_le hlogk_ge
      have hD0s_le : D0 + sig2 ≤ invL2 * (D0 + sig2 * Real.log (k : ℝ)) := by
        have h1 : 1 ≤ invL2 := le_max_left _ _
        have h2 : 1 ≤ invL2 * Real.log (k : ℝ) := by
          have : 1 / Real.log 2 ≤ invL2 := le_max_right _ _
          calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
            _ ≤ invL2 * Real.log (k : ℝ) :=
              mul_le_mul this hlogk_ge hlog2.le hinvL2_pos.le
        nlinarith [hD0_nn, hsig]
      have hDS_nn : 0 ≤ D0 + sig2 * Real.log (k : ℝ) := add_nonneg hD0_nn (mul_nonneg hsig hlogk_pos.le)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj := jensen_theorem_5_1 hm hmL hset hxstar k hk
      obtain ⟨hWk, hsumW⟩ := scheduleW_phase2 hγ₄ hα hge
      set s : ℕ → ℝ := fun t => ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂μ
      have hs_nn : ∀ t, 0 ≤ s t := fun t => integral_nonneg fun ω => sq_nonneg _
      have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (div_pos hγ₄ hα)
      have hk₀k : k₀ ≤ k := by
        rw [show k₀ = ⌈γ₄ / α⌉₊ from rfl, Nat.ceil_le, div_le_iff₀ hα, mul_comm]; exact hge
      have hW_pos : 0 < totalWeight γ₄ α k := by
        rw [hWk]; have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk₀k; linarith
      have hgap_sum : ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) ∂μ ≤
          1 / (2 * m * totalWeight γ₄ α k) * ∑ t ∈ Finset.Icc k₀ k, s t := by
        have h1 := hj.1.trans hj.2
        rwa [hsumW] at h1
      by_cases hk_lt : k < K₁
      · have hW_ge1 : 1 ≤ totalWeight γ₄ α k := by
          rw [hWk]; have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk₀k; linarith
        have hsum_le : ∑ t ∈ Finset.Icc k₀ k, s t ≤ Bsum * (D0 + sig2) := by
          have hsub : Finset.Icc k₀ k ⊆ Finset.Icc 1 K₁ := fun t ht =>
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
              by have := (Finset.mem_Icc.mp ht).2; omega⟩
          calc ∑ t ∈ Finset.Icc k₀ k, s t
              ≤ ∑ t ∈ Finset.Icc 1 K₁, s t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hs_nn t
            _ ≤ ∑ t ∈ Finset.Icc 1 K₁, max (B t) 0 * (D0 + sig2) := by
                refine Finset.sum_le_sum fun t ht => ?_
                exact (hB_run t (Finset.mem_Icc.mp ht).1).2.1.trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0s_nn)
            _ = Bsum * (D0 + sig2) := (Finset.sum_mul _ _ _).symm
        have hstep1 : 1 / (2 * m * totalWeight γ₄ α k) * ∑ t ∈ Finset.Icc k₀ k, s t ≤
            1 / (2 * m) * (Bsum * (D0 + sig2)) := by
          have hinv : 1 / (2 * m * totalWeight γ₄ α k) ≤ 1 / (2 * m) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc k₀ k, s t := Finset.sum_nonneg fun t _ => hs_nn t
          calc 1 / (2 * m * totalWeight γ₄ α k) * ∑ t ∈ Finset.Icc k₀ k, s t
              ≤ 1 / (2 * m) * ∑ t ∈ Finset.Icc k₀ k, s t := mul_le_mul_of_nonneg_right hinv hsum_nn
            _ ≤ 1 / (2 * m) * (Bsum * (D0 + sig2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have hk_le_K1 : (k : ℝ) ≤ (K₁ : ℝ) := Nat.cast_le.mpr hk_lt.le
        have hC2_ge : C_small ≤ C₂ :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        calc ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) ∂μ
            ≤ 1 / (2 * m) * (Bsum * (D0 + sig2)) := hgap_sum.trans hstep1
          _ ≤ 1 / (2 * m) * (Bsum * (invL2 * (D0 + sig2 * Real.log (k : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD0s_le hBsum_nn) (by positivity)
          _ = ((k : ℝ) / (2 * m) * Bsum * invL2) * (D0 + sig2 * Real.log (k : ℝ)) / (k : ℝ) := by
              field_simp [hk_pos.ne']
          _ ≤ C_small * (D0 + sig2 * Real.log (k : ℝ)) / (k : ℝ) := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hDS_nn) hk_pos.le
              dsimp only [C_small]
              have h1 : (k : ℝ) / (2 * m) ≤ (K₁ : ℝ) / (2 * m) :=
                div_le_div_of_nonneg_right hk_le_K1 (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hBsum_nn) hinvL2_pos.le
          _ ≤ C₂ * (D0 + sig2 * Real.log (k : ℝ)) / (k : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_ge hDS_nn) hk_pos.le
      · push Not at hk_lt
        have hkK : K ≤ k := (le_max_right (2 * k₀) K).trans ((le_max_right 2 _).trans hk_lt)
        have h2k₀_le : 2 * k₀ ≤ k := (le_max_left (2 * k₀) K).trans ((le_max_right 2 _).trans hk_lt)
        have hK_ge2 : 2 ≤ K := le_max_left _ _
        have hk₀_le_K : k₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
        have hK_le_K1 : K ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
        have hW_ge_half : (k : ℝ) / 2 ≤ totalWeight γ₄ α k := by
          rw [hWk]
          have : (2 * k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2k₀_le
          linarith
        have hsplit_sum : ∑ t ∈ Finset.Icc k₀ k, s t =
            (∑ t ∈ Finset.Icc k₀ (K - 1), s t) + ∑ t ∈ Finset.Icc K k, s t := by
          have hunion : Finset.Icc k₀ k = Finset.Icc k₀ (K - 1) ∪ Finset.Icc K k := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc k₀ (K - 1)) (Finset.Icc K k) :=
            Finset.disjoint_left.mpr fun t h1 h2 => by
              simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hunion, Finset.sum_union hdisj]
        have hhead : ∑ t ∈ Finset.Icc k₀ (K - 1), s t ≤ Bsum * (D0 + sig2) := by
          have hsub : Finset.Icc k₀ (K - 1) ⊆ Finset.Icc 1 K₁ := fun t ht =>
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
              by have := (Finset.mem_Icc.mp ht).2; omega⟩
          calc ∑ t ∈ Finset.Icc k₀ (K - 1), s t
              ≤ ∑ t ∈ Finset.Icc 1 K₁, s t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hs_nn t
            _ ≤ ∑ t ∈ Finset.Icc 1 K₁, max (B t) 0 * (D0 + sig2) := by
                refine Finset.sum_le_sum fun t ht => ?_
                exact (hB_run t (Finset.mem_Icc.mp ht).1).2.1.trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0s_nn)
            _ = Bsum * (D0 + sig2) := (Finset.sum_mul _ _ _).symm
        set e : ℕ → ℝ := fun t =>
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar t ∂μ
        have htail_prop := proposition_5_1.2.1 γ₁ (1 / 2) (L * sig2) e s K k hγ₁
          (by norm_num) (by positivity) (by omega) hkK
          (fun t ht _ => (recursion_theorem_5_1 hm hmL hδ hsig hf a η ha hratio x y z g hrun
            hgrowth hx1 hx1int hxstar t (by omega)).2.2)
          (fun t _ _ => hs_nn t)
          (fun t ht _ => by
            have ht_k0 : k₀ ≤ t := hk₀_le_K.trans ht
            have hge_t : γ₄ ≤ α * (t : ℝ) := by
              have : γ₄ / α ≤ (t : ℝ) := Nat.ceil_le.mp ht_k0
              rwa [div_le_iff₀ hα, mul_comm] at this
            have hηt : η t = 1 / (γ₁ * (t : ℝ)) := by
              rw [hη_eq t (by omega)]; unfold scheduleR; rw [if_neg (not_lt.mpr hge_t)]
            have hηt_le : η t ≤ 1 / (2 * (1 + δ) * L) := by
              rw [hηt]
              have hK_ceil : ⌈γ₄ / γ₁⌉₊ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
              have hdiv : γ₄ / γ₁ ≤ (t : ℝ) := Nat.ceil_le.mp hK_ceil
              have hmul_le : 2 * (1 + δ) * L ≤ γ₁ * (t : ℝ) := by
                have := (div_le_iff₀ hγ₁).mp hdiv
                dsimp only [γ₄] at this; linarith
              exact one_div_le_one_div_of_le (by positivity) hmul_le
            have hrec := (recursion_theorem_5_1 hm hmL hδ hsig hf a η ha hratio x y z g hrun
              hgrowth hx1 hx1int hxstar t (by omega)).2.1 hηt_le
            rw [hηt] at hrec
            have h1 : 1 / (γ₁ * (t : ℝ)) / 2 = 1 / 2 * (1 / (γ₁ * (t : ℝ))) := by ring
            have h2 : L * (1 / (γ₁ * (t : ℝ))) ^ 2 * sig2 =
                L * sig2 * (1 / (γ₁ * (t : ℝ))) ^ 2 := by ring
            linarith)
        have heK : e K ≤ BK1 * (D0 + sig2) := by
          have h := (hB_run (K - 1) (by omega)).2.2
          rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at h
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0s_nn)
        have htail : ∑ t ∈ Finset.Icc K k, s t ≤
            2 * γ₁ * ((K : ℝ) - 1) * BK1 * (D0 + sig2) +
              2 * L / γ₁ * (1 + 1 / Real.log 2) * (sig2 * Real.log (k : ℝ)) := by
          have h1 : ∑ t ∈ Finset.Icc K k, s t ≤
              2 * γ₁ * ((K : ℝ) - 1) * e K + 2 * (L * sig2 / γ₁ * (Real.log (k : ℝ) + 1)) := by
            linarith [htail_prop]
          have hK1_nn : 0 ≤ 2 * γ₁ * ((K : ℝ) - 1) := by
            have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
            have : 0 ≤ (K : ℝ) - 1 := by linarith
            positivity
          have h2 : 2 * γ₁ * ((K : ℝ) - 1) * e K ≤ 2 * γ₁ * ((K : ℝ) - 1) * (BK1 * (D0 + sig2)) :=
            mul_le_mul_of_nonneg_left heK hK1_nn
          have hlog_add : Real.log (k : ℝ) + 1 ≤ (1 + 1 / Real.log 2) * Real.log (k : ℝ) := by
            have : 1 ≤ 1 / Real.log 2 * Real.log (k : ℝ) := by
              calc (1 : ℝ) = 1 / Real.log 2 * Real.log 2 := by field_simp [hlog2.ne']
                _ ≤ 1 / Real.log 2 * Real.log (k : ℝ) :=
                  mul_le_mul_of_nonneg_left hlogk_ge (by positivity)
            nlinarith
          have h3 : 2 * (L * sig2 / γ₁ * (Real.log (k : ℝ) + 1)) ≤
              2 * L / γ₁ * (1 + 1 / Real.log 2) * (sig2 * Real.log (k : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hlog_add (show 0 ≤ 2 * L * sig2 / γ₁ by positivity)
            have hl : 2 * L * sig2 / γ₁ * (Real.log (k : ℝ) + 1) =
                2 * (L * sig2 / γ₁ * (Real.log (k : ℝ) + 1)) := by ring
            have hr : 2 * L * sig2 / γ₁ * ((1 + 1 / Real.log 2) * Real.log (k : ℝ)) =
                2 * L / γ₁ * (1 + 1 / Real.log 2) * (sig2 * Real.log (k : ℝ)) := by ring
            linarith only [hmul, hl, hr]
          have h2' : 2 * γ₁ * ((K : ℝ) - 1) * (BK1 * (D0 + sig2)) =
              2 * γ₁ * ((K : ℝ) - 1) * BK1 * (D0 + sig2) := by ring
          linarith only [h1, h2, h2', h3]
        have htot_sum : ∑ t ∈ Finset.Icc k₀ k, s t ≤
            (Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * invL2 * (D0 + sig2 * Real.log (k : ℝ)) +
              2 * L / γ₁ * (1 + 1 / Real.log 2) * (D0 + sig2 * Real.log (k : ℝ)) := by
          have hK_sub_nn : 0 ≤ (K : ℝ) - 1 := by
            have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
            linarith only [hK2r]
          have hcoef_nn : 0 ≤ Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1 :=
            add_nonneg hBsum_nn (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hγ₁.le) hK_sub_nn) hBK1_nn)
          have h1 : (Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * (D0 + sig2) ≤
              (Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * (invL2 * (D0 + sig2 * Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hD0s_le hcoef_nn
          have h1' : (Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * (invL2 * (D0 + sig2 * Real.log (k : ℝ))) =
              (Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * invL2 * (D0 + sig2 * Real.log (k : ℝ)) := by ring
          have h1L2 : (Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * (D0 + sig2) =
              Bsum * (D0 + sig2) + 2 * γ₁ * ((K : ℝ) - 1) * BK1 * (D0 + sig2) := by ring
          have h2 : 2 * L / γ₁ * (1 + 1 / Real.log 2) * (sig2 * Real.log (k : ℝ)) ≤
              2 * L / γ₁ * (1 + 1 / Real.log 2) * (D0 + sig2 * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD0_nn)
              (mul_nonneg (div_nonneg (mul_nonneg two_pos.le hL.le) hγ₁.le)
                (add_nonneg zero_le_one (div_nonneg zero_le_one hlog2.le)))
          linarith only [hsplit_sum, hhead, htail, h1, h1', h1L2, h2]
        have hinv_W : 1 / (2 * m * totalWeight γ₄ α k) ≤ 1 / (m * (k : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hm hk_pos) (by nlinarith only [hm, hW_ge_half])
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc k₀ k, s t := Finset.sum_nonneg fun t _ => hs_nn t
        have hC2_ge : C_tail_D + C_tail_S ≤ C₂ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        calc ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) ∂μ
            ≤ 1 / (2 * m * totalWeight γ₄ α k) * ∑ t ∈ Finset.Icc k₀ k, s t := hgap_sum
          _ ≤ 1 / (m * (k : ℝ)) * ∑ t ∈ Finset.Icc k₀ k, s t :=
              mul_le_mul_of_nonneg_right hinv_W hsum_nn
          _ ≤ 1 / (m * (k : ℝ)) *
                ((Bsum + 2 * γ₁ * ((K : ℝ) - 1) * BK1) * invL2 * (D0 + sig2 * Real.log (k : ℝ)) +
                  2 * L / γ₁ * (1 + 1 / Real.log 2) * (D0 + sig2 * Real.log (k : ℝ))) :=
              mul_le_mul_of_nonneg_left htot_sum (by positivity)
          _ = (C_tail_D + C_tail_S) * (D0 + sig2 * Real.log (k : ℝ)) / (k : ℝ) := by
              dsimp only [C_tail_D, C_tail_S]; field_simp [hm.ne', hk_pos.ne']
          _ ≤ C₂ * (D0 + sig2 * Real.log (k : ℝ)) / (k : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_ge hDS_nn) hk_pos.le

private lemma clauseC :
    ∀ (m L δ sig2 α : ℝ) (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ →
      ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (a η : ℕ → ℝ)
        (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
      0 < m → m ≤ L → 0 < sig2 →
      TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
      ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ k : ℕ, 1 ≤ k →
        ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
          C₃ * (Real.exp (-(1 / (2 * (1 + δ) * Real.sqrt (L / m)) * (k : ℝ))) +
            Real.log k / (k : ℝ) * sig2) := by
  intro m L δ sig2 α d Ω mΩ μ _ 𝒢 f a η x y z g xstar hm hmL hsig_pos hset hxstar
  have hδ : 0 ≤ δ := hset.2.1
  have hα : 0 < α := hset.2.2.2.1
  have hL : 0 < L := hm.trans_le hmL
  obtain ⟨C₁, hC₁_pos, hA⟩ := clauseA m L δ hm hmL hδ
  obtain ⟨C₂, hC₂_pos, hB⟩ := clauseB m L δ α hm hmL hδ hα
  set γ₄ : ℝ := 2 * L * (1 + δ)
  set c : ℝ := 1 / (2 * (1 + δ) * Real.sqrt (L / m))
  set D0 : ℝ := ∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ
  have hD0_nn : 0 ≤ D0 := integral_nonneg fun ω => sq_nonneg _
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₃ : ℝ := max 1 (max (D0 * Real.exp c / (2 * m))
    (max (C₁ * (D0 + sig2 / α * Real.exp (c * γ₄ / α)))
         (C₂ * (D0 / (sig2 * Real.log 2) + 1))))
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₃, hC₃_pos, fun k hk => ?_⟩
  have hA_k := hA α d Ω mΩ μ ‹_› 𝒢 f sig2 a η x y z g xstar hset hxstar k hk
  have hB_k := hB d Ω mΩ μ ‹_› 𝒢 f sig2 a η x y z g xstar hset hxstar k hk
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hg1 := gap_one_bound hm hmL hset hxstar
    have hC3_ge : D0 * Real.exp c / (2 * m) ≤ C₃ :=
      (le_max_left _ _).trans (le_max_right _ _)
    simp only [Nat.cast_one, mul_one, Real.log_one, zero_div, zero_mul, add_zero]
    have hex : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : 1 / (2 * m) * D0 = (D0 * Real.exp c / (2 * m)) * Real.exp (-c) := by
      calc 1 / (2 * m) * D0 = 1 / (2 * m) * D0 * (Real.exp c * Real.exp (-c)) := by rw [hex, mul_one]
        _ = (D0 * Real.exp c / (2 * m)) * Real.exp (-c) := by ring
    exact hg1.trans (by rw [h1]; exact mul_le_mul_of_nonneg_right hC3_ge (Real.exp_pos _).le)
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
    have hlogk_pos : 0 < Real.log (k : ℝ) := hlog2.trans_le hlogk_ge
    by_cases hlt : α * (k : ℝ) < γ₄
    · have h1 := hA_k hlt
      have hk_lt_div : (k : ℝ) < γ₄ / α := (lt_div_iff₀ hα).mpr (by linarith)
      have hexp_ge : 1 ≤ Real.exp (c * γ₄ / α) * Real.exp (-(c * (k : ℝ))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hck : c * (k : ℝ) ≤ c * (γ₄ / α) := mul_le_mul_of_nonneg_left hk_lt_div.le hc_pos.le
        have : c * γ₄ / α = c * (γ₄ / α) := by ring
        linarith
      have hsig_le : sig2 / (α * (k : ℝ)) ≤
          (sig2 / α * Real.exp (c * γ₄ / α)) * Real.exp (-(c * (k : ℝ))) := by
        have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hdiv : sig2 / (α * (k : ℝ)) ≤ sig2 / α :=
          div_le_div_of_nonneg_left hsig_pos.le hα (by nlinarith)
        calc sig2 / (α * (k : ℝ)) ≤ sig2 / α := hdiv
          _ = sig2 / α * 1 := (mul_one _).symm
          _ ≤ sig2 / α * (Real.exp (c * γ₄ / α) * Real.exp (-(c * (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left hexp_ge (by positivity)
          _ = (sig2 / α * Real.exp (c * γ₄ / α)) * Real.exp (-(c * (k : ℝ))) := by ring
      have hC3_ge : C₁ * (D0 + sig2 / α * Real.exp (c * γ₄ / α)) ≤ C₃ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hlog_nn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) * sig2 := by positivity
      calc ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) ∂μ
          ≤ C₁ * (D0 * Real.exp (-(c * (k : ℝ))) + sig2 / (α * (k : ℝ))) := h1
        _ ≤ C₁ * (D0 * Real.exp (-(c * (k : ℝ))) +
              (sig2 / α * Real.exp (c * γ₄ / α)) * Real.exp (-(c * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hsig_le) hC₁_pos.le
        _ = (C₁ * (D0 + sig2 / α * Real.exp (c * γ₄ / α))) * Real.exp (-(c * (k : ℝ))) := by ring
        _ ≤ C₃ * Real.exp (-(c * (k : ℝ))) := mul_le_mul_of_nonneg_right hC3_ge (Real.exp_pos _).le
        _ ≤ C₃ * (Real.exp (-(c * (k : ℝ))) + Real.log (k : ℝ) / (k : ℝ) * sig2) := by
            nlinarith [hC₃_pos, hlog_nn]
    · push Not at hlt
      have h1 := hB_k hlt
      have hD0_le : D0 ≤ (D0 / (sig2 * Real.log 2)) * (sig2 * Real.log (k : ℝ)) := by
        have hden : 0 < sig2 * Real.log 2 := mul_pos hsig_pos hlog2
        calc D0 = (D0 / (sig2 * Real.log 2)) * (sig2 * Real.log 2) := by field_simp [hden.ne']
          _ ≤ (D0 / (sig2 * Real.log 2)) * (sig2 * Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogk_ge hsig_pos.le) (by positivity)
      have hC3_ge : C₂ * (D0 / (sig2 * Real.log 2) + 1) ≤ C₃ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hexp_nn : 0 ≤ Real.exp (-(c * (k : ℝ))) := (Real.exp_pos _).le
      calc ∫ ω, (f (tailAverage γ₄ α (fun t => x t ω) k) - f xstar) ∂μ
          ≤ C₂ * (D0 + sig2 * Real.log (k : ℝ)) / (k : ℝ) := h1
        _ ≤ C₂ * ((D0 / (sig2 * Real.log 2)) * (sig2 * Real.log (k : ℝ)) +
              sig2 * Real.log (k : ℝ)) / (k : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hD0_le le_rfl) hC₂_pos.le)
              hk_pos.le
        _ = (C₂ * (D0 / (sig2 * Real.log 2) + 1)) * (Real.log (k : ℝ) / (k : ℝ) * sig2) := by ring
        _ ≤ C₃ * (Real.log (k : ℝ) / (k : ℝ) * sig2) :=
            mul_le_mul_of_nonneg_right hC3_ge (by positivity)
        _ ≤ C₃ * (Real.exp (-(c * (k : ℝ))) + Real.log (k : ℝ) / (k : ℝ) * sig2) := by
            nlinarith [hC₃_pos, hexp_nn]

end AccelSGDGrowthThm51

open MeasureTheory AccelSGDGrowth

universe u

theorem solution :
    (∀ m L δ : ℝ, 0 < m → m ≤ L → 0 ≤ δ →
      ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (α : ℝ) (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ →
        ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (sig2 : ℝ) (a η : ℕ → ℝ)
          (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
        TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
        ∀ k : ℕ, 1 ≤ k → α * (k : ℝ) < 2 * L * (1 + δ) →
          ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
            C₁ * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) *
                Real.exp (-(1 / (2 * (1 + δ) * Real.sqrt (L / m)) * (k : ℝ))) +
              sig2 / (α * (k : ℝ)))) ∧
    (∀ m L δ α : ℝ, 0 < m → m ≤ L → 0 ≤ δ → 0 < α →
      ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ →
        ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (sig2 : ℝ) (a η : ℕ → ℝ)
          (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
        TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
        ∀ k : ℕ, 1 ≤ k → 2 * L * (1 + δ) ≤ α * (k : ℝ) →
          ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
            C₂ * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2 * Real.log k) / (k : ℝ)) ∧
    (∀ (m L δ sig2 α : ℝ) (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ →
      ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (a η : ℕ → ℝ)
        (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
      0 < m → m ≤ L → 0 < sig2 →
      TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
      ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ k : ℕ, 1 ≤ k →
        ∫ ω, (f (tailAverage (2 * L * (1 + δ)) α (fun t => x t ω) k) - f xstar) ∂μ ≤
          C₃ * (Real.exp (-(1 / (2 * (1 + δ) * Real.sqrt (L / m)) * (k : ℝ))) +
            Real.log k / (k : ℝ) * sig2)) :=
  ⟨AccelSGDGrowthThm51.clauseA, AccelSGDGrowthThm51.clauseB, AccelSGDGrowthThm51.clauseC⟩
