-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.theorem_1_1_rat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:34.299471+00:00
-- url     : https://prove2.me/submissions/b9a89abe-cb76-4f35-bae9-6c7cef9a538e

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Theorems.hex_59.hex_bd.Thm_RecoveryStorage3SUM_Variant_prep_failure_prob
import Theorems.hex_49.hex_5c.Thm_RecoveryStorage3SUM_Variant_support
import Theorems.hex_a4.hex_24.Thm_RecoveryStorage3SUM_Variant_space
import Theorems.hex_c6.hex_d9.Thm_RecoveryStorage3SUM_Variant_prep_ram
import Theorems.hex_da.hex_42.Thm_RecoveryStorage3SUM_Variant_query_ram
import Theorems.hex_f8.hex_bf.Thm_RecoveryStorage3SUM_Sampler_coinLaw_run

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Sampler

/-- More fuel does not change a halted run. -/
theorem glue_exec_mono {w : ℕ} (P : List Instr) (ω : Coins) (t : ℕ) :
    ∀ (t' pc c : ℕ) (m m' : ℤ → BitVec w), exec P ω t pc c m = some m' → t ≤ t' →
      exec P ω t' pc c m = some m' := by
  induction t with
  | zero => intro t' pc c m m' h _; simp [exec] at h
  | succ t ih =>
    intro t' pc c m m' h ht
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    have ht' : t ≤ t'' := by omega
    rw [exec] at h ⊢
    cases hI : P.getD pc .halt <;> simp only [hI] at h ⊢ <;> first | exact h | exact ih _ _ _ _ _ h ht'

/-- Comparison of soft bounds with a larger log exponent. -/
theorem glue_softBound_le (α C₁ C : ℝ) (e₁ e n : ℕ) (he : e₁ ≤ e) (hC0 : 0 ≤ C)
    (hC : C₁ ≤ C * Real.log 2 ^ (e - e₁)) :
    softBound C₁ α e₁ n ≤ softBound C α e n := by
  unfold softBound
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by have := n.cast_nonneg (α := ℝ); linarith)
  have hl0 : 0 ≤ Real.log ((n : ℝ) + 2) := le_trans hl2.le hl
  have hpow : 0 ≤ ((n : ℝ) + 2) ^ α := Real.rpow_nonneg (by positivity) α
  have hsplit : Real.log ((n : ℝ) + 2) ^ e =
      Real.log ((n : ℝ) + 2) ^ e₁ * Real.log ((n : ℝ) + 2) ^ (e - e₁) := by
    rw [← pow_add]; congr 1; omega
  have h1 : Real.log 2 ^ (e - e₁) ≤ Real.log ((n : ℝ) + 2) ^ (e - e₁) :=
    pow_le_pow_left₀ hl2.le hl _
  rw [hsplit]
  have hA : 0 ≤ ((n : ℝ) + 2) ^ α * Real.log ((n : ℝ) + 2) ^ e₁ :=
    mul_nonneg hpow (pow_nonneg hl0 _)
  calc C₁ * ((n : ℝ) + 2) ^ α * Real.log ((n : ℝ) + 2) ^ e₁
      = C₁ * (((n : ℝ) + 2) ^ α * Real.log ((n : ℝ) + 2) ^ e₁) := by ring
    _ ≤ (C * Real.log 2 ^ (e - e₁)) * (((n : ℝ) + 2) ^ α * Real.log ((n : ℝ) + 2) ^ e₁) :=
        mul_le_mul_of_nonneg_right hC hA
    _ ≤ (C * Real.log ((n : ℝ) + 2) ^ (e - e₁)) *
          (((n : ℝ) + 2) ^ α * Real.log ((n : ℝ) + 2) ^ e₁) := by
        apply mul_le_mul_of_nonneg_right _ hA
        exact mul_le_mul_of_nonneg_left h1 hC0
    _ = C * ((n : ℝ) + 2) ^ α *
          (Real.log ((n : ℝ) + 2) ^ e₁ * Real.log ((n : ℝ) + 2) ^ (e - e₁)) := by ring

/-- From the per-target answers of a good stored object to the output convention of the goal. -/
theorem glue_answers {w : ℕ} (cfg : Cfg) (H κ q n : ℕ) (as bs : List ℤ) {J K L : ℕ}
    (st : Stored as.toFinset J K L) (hgood : GoodSt cfg H κ as bs st) (hn : as.length = n)
    (as' bs' cs : List ℤ) (hq : LegalQuery H κ q n as bs as' bs' cs) (mQ : ℤ → BitVec w)
    (h : AnswersAs mQ (targetAns cfg as bs st as'.toFinset bs'.toFinset) cs) :
    AnswersCorrectly mQ as' bs' cs := by
  have key : ∀ c ∈ cs, (targetAns cfg as bs st as'.toFinset bs'.toFinset c = true ↔
      TargetYes as' bs' c) := by
    intro c hc
    have hA' : as'.toFinset ⊆ as.toFinset := fun x hx =>
      List.mem_toFinset.mpr (hq.as'_subset x (List.mem_toFinset.mp hx))
    have hB' : bs'.toFinset ⊆ bs.toFinset := fun x hx =>
      List.mem_toFinset.mpr (hq.bs'_subset x (List.mem_toFinset.mp hx))
    have hpb : PolyBounded H κ as.length c := by rw [hn]; exact hq.cs_bounded c hc
    rw [hgood _ hA' _ hB' c hpb]
    simp only [List.mem_toFinset, TargetYes]
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, ?_⟩
  · rw [h0]
    by_cases hY : ThreeSumYes as' bs' cs
    · have : cs.any (targetAns cfg as bs st as'.toFinset bs'.toFinset) = true := by
        obtain ⟨c, hc, hct⟩ := hY
        exact List.any_eq_true.mpr ⟨c, hc, (key c hc).mpr hct⟩
      rw [if_pos this, if_pos hY]
    · have : ¬ cs.any (targetAns cfg as bs st as'.toFinset bs'.toFinset) = true := by
        intro hany
        obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp hany
        exact hY ⟨c, hc, (key c hc).mp hct⟩
      rw [if_neg this, if_neg hY]
  · intro i c hic
    rw [h1 i c hic]
    have hc : c ∈ cs := List.mem_of_getElem? hic
    by_cases hT : TargetYes as' bs' c
    · rw [if_pos ((key c hc).mpr hT), if_pos hT]
    · have : ¬ targetAns cfg as bs st as'.toFinset bs'.toFinset c = true :=
        fun h' => hT ((key c hc).mp h')
      rw [if_neg this, if_neg hT]

end RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant in
/-- Theorem 1.1 for a rational tradeoff exponent `ε = a / c ∈ [0, 1/2]`. -/
theorem solution (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (H κ q : ℕ)
    (hH : 1 ≤ H) (hq : 1 ≤ q) (d : ℝ) (hd : 0 < d) :
    ∃ (b e : ℕ) (C : ℝ) (D : Oracle), 0 < b ∧ 0 < C ∧ CoinFree D.query ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
        D.PrepWithin (wordWidth b n) (prepInput as bs) (softSteps C 2 e n)
            (softBound C (2 - (a : ℝ) / c) e n) ∧
          coinLaw {ω : Coins | ¬ PreprocessingSucceeds D H κ q n (wordWidth b n)
              (softSteps C 2 e n) (softSteps C (3 / 2 + (a : ℝ) / c) e n) as bs ω} ≤
            ENNReal.ofReal (((n : ℝ) + 2) ^ (-d)) := by
  obtain ⟨cfg, rfl, rfl, hD, hprob⟩ := prep_failure_prob a c hc hac H κ hH d hd
  obtain ⟨b₁, hb₁⟩ := prep_ram cfg hc hac hD H κ
  obtain ⟨b₂, hb₂⟩ := query_ram cfg hc hac hD H κ q
  obtain ⟨e₁, C₁, P, hC₁, hP⟩ := hb₁ (max b₁ b₂ + 1) (by omega)
  obtain ⟨e₂, C₂, Q, hC₂, hQcf, hQ⟩ := hb₂ (max b₁ b₂ + 1) (by omega)
  obtain ⟨e₃, C₃, hC₃, hS⟩ := space cfg hc hac hD (max b₁ b₂ + 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set b := max b₁ b₂ + 1 with hb
  set e := e₁ + e₂ + e₃ with he
  set C := (C₁ + C₂ + C₃ + 1) / Real.log 2 ^ e with hCdef
  have hCpos : 0 < C := by positivity
  -- every constant is dominated
  have hdom : ∀ (Ci : ℝ) (ei : ℕ), 0 < Ci → Ci ≤ C₁ + C₂ + C₃ + 1 → ei ≤ e →
      ∀ (α : ℝ) (n : ℕ), softBound Ci α ei n ≤ softBound C α e n := by
    intro Ci ei hCi hCi' hei α n
    apply glue_softBound_le α Ci C ei e n hei hCpos.le
    have hsplit : Real.log 2 ^ e = Real.log 2 ^ ei * Real.log 2 ^ (e - ei) := by
      rw [← pow_add]; congr 1; omega
    have hp1 : 0 < Real.log 2 ^ (e - ei) := pow_pos hl2 _
    have hp2 : 0 < Real.log 2 ^ ei := pow_pos hl2 _
    have hp3 : Real.log 2 ^ ei ≤ 1 := pow_le_one₀ hl2.le hl2'.le
    rw [hCdef, hsplit, div_mul_eq_mul_div, mul_div_mul_right _ _ hp1.ne']
    rw [le_div_iff₀ hp2]
    calc Ci * Real.log 2 ^ ei ≤ Ci * 1 := mul_le_mul_of_nonneg_left hp3 hCi.le
      _ ≤ C₁ + C₂ + C₃ + 1 := by linarith
  have hS1 : ∀ n, softSteps C₁ 2 e₁ n ≤ softSteps C 2 e n := fun n =>
    Nat.ceil_mono (hdom C₁ e₁ hC₁ (by linarith) (by omega) 2 n)
  have hS2 : ∀ n, softSteps C₂ (3 / 2 + (cfg.a : ℝ) / cfg.c) e₂ n ≤
      softSteps C (3 / 2 + (cfg.a : ℝ) / cfg.c) e n := fun n =>
    Nat.ceil_mono (hdom C₂ e₂ hC₂ (by linarith) (by omega) _ _)
  refine ⟨b, e, C, ⟨P, Q⟩, by omega, hCpos, hQcf, ?_⟩
  intro n as bs hin
  have hlen : as.length = n := hin.as_length
  subst hlen
  have hblen : bs.length = as.length := by rw [hin.bs_length, hin.as_length]
  refine ⟨?_, ?_⟩
  · intro ω
    obtain ⟨mP, hrun, hst⟩ := hP _ as bs hin ω
    refine ⟨mP, glue_exec_mono _ _ _ _ _ _ _ _ hrun (hS1 _), ?_⟩
    have hsp := hS as bs hin.as_nodup hin.bs_nodup hblen _
      (support cfg hc hac as bs hin.as_nodup ω)
    unfold storedLength
    rw [hst.1]
    push_cast
    exact le_trans hsp (hdom C₃ e₃ hC₃ (by linarith) (by omega) _ _)
  · have hsub : {ω : Coins | ¬ PreprocessingSucceeds ⟨P, Q⟩ H κ q as.length (wordWidth b as.length)
        (softSteps C 2 e as.length) (softSteps C (3 / 2 + (cfg.a : ℝ) / cfg.c) e as.length) as bs ω} ⊆
        {ω : Coins | ¬ GoodSt cfg H κ as bs ((prepSampler cfg as bs).run ω 0).1} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      intro hgood
      apply hω
      obtain ⟨mP, hrun, hst⟩ := hP _ as bs hin ω
      refine ⟨mP, glue_exec_mono _ _ _ _ _ _ _ _ hrun (hS1 _), ?_⟩
      intro as' bs' cs hlq ω'
      obtain ⟨mQ, hrunQ, hans⟩ := hQ _ as bs hin _ (support cfg hc hac as bs hin.as_nodup ω)
        mP hst as' bs' cs hlq ω'
      exact ⟨mQ, glue_exec_mono _ _ _ _ _ _ _ _ hrunQ (hS2 _),
        glue_answers cfg H κ q _ as bs _ hgood rfl as' bs' cs hlq mQ hans⟩
    calc _ ≤ coinLaw {ω : Coins | ¬ GoodSt cfg H κ as bs ((prepSampler cfg as bs).run ω 0).1} :=
          MeasureTheory.measure_mono hsub
      _ = ENNReal.ofReal ((prepSampler cfg as bs).prob fun st => ¬ GoodSt cfg H κ as bs st) :=
          (RecoveryStorage3SUM.Sampler.coinLaw_run (prepSampler cfg as bs)
            (fun st => ¬ GoodSt cfg H κ as bs st) 0).2
      _ ≤ ENNReal.ofReal (((as.length : ℝ) + 2) ^ (-d)) :=
          ENNReal.ofReal_le_ofReal (hprob _ as bs hin)
