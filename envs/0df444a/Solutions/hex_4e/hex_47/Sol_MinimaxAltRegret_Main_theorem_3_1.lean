-- Prove2me | solution 1 for MinimaxAltRegret.Main.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:11:32.707181+00:00
-- url     : https://prove2.me/submissions/2797c0bf-492d-4a78-87bb-21c85b197819

import Mathlib
import Definitions.hex_bb.hex_22.Def_MinimaxAltRegret_Main_Experts
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.ThmA

lemma exists_bits (b : ℕ → Bool) : ∀ m : ℕ, ∃ i < 2^m, ∀ t < m, Nat.testBit i t = b t
  | 0 => ⟨0, by simp, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | m+1 => by
    obtain ⟨i, hi, hbits⟩ := exists_bits b m
    refine ⟨if b m then 2^m + i else i, ?_, ?_⟩
    · split_ifs <;> rw [pow_succ] <;> omega
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · split_ifs
        · rw [Nat.testBit_two_pow_add_gt h]; exact hbits t h
        · exact hbits t h
      · subst h
        cases hb : b t
        · simp [Nat.testBit_eq_false_of_lt hi]
        · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hi]

def sgn (d t : ℕ) (β : Bool) : ExpertVector d :=
  fun i => if Nat.testBit i.val t = β then -1 else 1

def loss (d m : ℕ) (b : ℕ → Bool) (t : ℕ) : ExpertVector d :=
  if t < m then sgn d t (b t) else 0

lemma sgn_not (d t : ℕ) (β : Bool) : sgn d t (!β) = -(sgn d t β) := by
  funext i
  simp only [sgn, Pi.neg_apply]
  cases h : Nat.testBit i.val t <;> cases β <;> simp

lemma loss_mem (d m : ℕ) (b : ℕ → Bool) (t : ℕ) (i : Fin d) :
    loss d m b t i ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold loss sgn
  split_ifs with h1
  · simp only [Set.mem_Icc]; split_ifs <;> norm_num
  · simp

lemma dot_neg {d : ℕ} (x v : ExpertVector d) : expertDot x (-v) = -expertDot x v := by
  simp [expertDot, Finset.sum_neg_distrib]

lemma dot_zero {d : ℕ} (x : ExpertVector d) : expertDot x 0 = 0 := by
  simp [expertDot]

lemma dot_single {d : ℕ} (i : Fin d) (v : ExpertVector d) :
    expertDot (Pi.single i 1) v = v i := by
  simp [expertDot, Pi.single_apply]

lemma dot_ge {d : ℕ} (x v : ExpertVector d) (hx : x ∈ stdSimplex ℝ (Fin d))
    (hv : ∀ i, -1 ≤ v i) : -1 ≤ expertDot x v := by
  unfold expertDot
  calc (-1 : ℝ) = ∑ i, x i * (-1) := by rw [← Finset.sum_mul, hx.2]; ring
    _ ≤ ∑ i, x i * v i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (hx.1 i))

lemma sSup_translate {α : Type*} (S : Set α) (hS : S.Nonempty) (g : α → ℝ)
    (hbdd : BddAbove (g '' S)) (A : ℝ) :
    sSup ((fun u => A + g u) '' S) = A + sSup (g '' S) := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd' : BddAbove ((fun u => A + g u) '' S) := by
    refine ⟨A + B, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    exact add_le_add_right (hB ⟨u, hu, rfl⟩) A
  apply le_antisymm
  · apply csSup_le (hS.image _)
    rintro y ⟨u, hu, rfl⟩
    exact add_le_add_right (le_csSup ⟨B, hB⟩ ⟨u, hu, rfl⟩) A
  · rw [← le_sub_iff_add_le']
    apply csSup_le (hS.image _)
    rintro y ⟨u, hu, rfl⟩
    rw [le_sub_iff_add_le']
    exact le_csSup hbdd' ⟨u, hu, rfl⟩

/-- The comparator part of the expert regret. -/
def compPart {d : ℕ} (T : ℕ) (ℓ : ℕ → ExpertVector d) (u : ExpertVector d) : ℝ :=
  ∑ t ∈ Finset.range T, -(2 * expertDot u (ℓ t))

lemma compPart_bdd {d : ℕ} (T : ℕ) (ℓ : ℕ → ExpertVector d) :
    BddAbove (compPart T ℓ '' stdSimplex ℝ (Fin d)) := by
  apply (isCompact_stdSimplex ℝ (Fin d)).bddAbove_image
  apply Continuous.continuousOn
  unfold compPart expertDot
  fun_prop

lemma regret_eq {d : ℕ} (hd : 0 < d) (T : ℕ) (ℓ p : ℕ → ExpertVector d) :
    expertRegret T ℓ p =
      (∑ t ∈ Finset.range T, (expertDot (p t) (ℓ t) + expertDot (p (t+1)) (ℓ t))) +
        sSup (compPart T ℓ '' stdSimplex ℝ (Fin d)) := by
  unfold expertRegret alternatingRegret
  rw [← sSup_translate _ ⟨_, single_mem_stdSimplex ℝ (⟨0, hd⟩ : Fin d)⟩ _ (compPart_bdd T ℓ)]
  congr 1
  apply Set.image_congr
  intro u _
  unfold compPart
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring


theorem thm31 : ∀ (d T : ℕ), 2 ≤ d → Real.log (d : ℝ) / Real.log 2 ≤ (T : ℝ) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (learner : HistoryLearner (ExpertAction d) (ExpertVector d) Ω),
    ∃ ℓ : ℕ → ExpertVector d, expertLosses d T ℓ ∧
      Integrable (fun ω => expertRegret T ℓ
        (fun t => (response learner ℓ t ω).val)) μ ∧
      (⌊Real.log (d : ℝ) / Real.log 2⌋ : ℤ) ≤
        ∫ ω, expertRegret T ℓ (fun t => (response learner ℓ t ω).val) ∂μ := by
  intro d T hd hT Ω _ μ _ learner
  have hd0 : 0 < d := by omega
  set m := Nat.log 2 d with hm
  have hfloor : ⌊Real.log d / Real.log 2⌋ = (m : ℤ) := by
    have : Real.log d / Real.log 2 = Real.logb ((2:ℕ):ℝ) d := by simp [Real.logb]
    rw [this, Real.floor_logb_natCast (by positivity), Int.log_natCast]
  have hmT : m ≤ T := by
    have h1 : ((m:ℤ):ℝ) ≤ Real.log d / Real.log 2 := hfloor ▸ Int.floor_le _
    have h2 : (m:ℝ) ≤ T := by push_cast at h1; exact h1.trans hT
    exact_mod_cast h2
  have hpow : 2^m ≤ d := Nat.pow_log_le_self 2 (by omega)
  let x : (ℕ → Bool) → ℕ → Ω → ExpertVector d :=
    fun b t ω => (response learner (loss d m b) t ω).val
  have hx_mem : ∀ b t ω, x b t ω ∈ stdSimplex ℝ (Fin d) := fun b t ω =>
    (response learner (loss d m b) t ω).property
  have hx_meas : ∀ b t i, Measurable (fun ω => x b t ω i) := fun b t i =>
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp (learner.measurable_choose _ _))
  have hx_int : ∀ b t i, Integrable (fun ω => x b t ω i) μ := by
    intro b t i
    refine Integrable.of_bound (hx_meas b t i).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    have h0 := (hx_mem b t ω).1 i
    have h1 : x b t ω i ≤ 1 := by
      rw [← (hx_mem b t ω).2]
      exact Finset.single_le_sum (fun j _ => (hx_mem b t ω).1 j) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hdot_int : ∀ b t (v : ExpertVector d), Integrable (fun ω => expertDot (x b t ω) v) μ := by
    intro b t v
    unfold expertDot
    exact integrable_finsetSum _ (fun i _ => (hx_int b t i).mul_const _)
  have hagree : ∀ b b' t, (∀ s < t, b s = b' s) → x b t = x b' t := by
    intro b b' t h
    funext ω
    have : (fun i : Fin t => loss d m b i.val) = (fun i => loss d m b' i.val) := by
      funext i; simp [loss, h i.val i.isLt]
    simp only [x, response, this]
  let E : (ℕ → Bool) → ℕ → ℝ := fun b t => ∫ ω, expertDot (x b t ω) (loss d m b t) ∂μ
  have hchoice : ∀ k, ∃ b : ℕ → Bool, ∀ t < k, 0 ≤ E b t := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => true, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      let φ : Bool → ℝ := fun β =>
        ∫ ω, expertDot (x b k ω) (loss d m (Function.update b k β) k) ∂μ
      have hφ : ∃ β, 0 ≤ φ β := by
        by_cases hkm : k < m
        · have : φ false = - φ true := by
            simp only [φ, loss, if_pos hkm, Function.update_self]
            rw [show (false) = !true from rfl, sgn_not]
            simp_rw [dot_neg]; rw [integral_neg]
          by_cases h : 0 ≤ φ true
          · exact ⟨true, h⟩
          · exact ⟨false, by rw [this]; linarith⟩
        · refine ⟨true, ?_⟩
          simp only [φ, loss, if_neg hkm, dot_zero, integral_zero, le_refl]
      obtain ⟨β, hβ⟩ := hφ
      refine ⟨Function.update b k β, fun t ht => ?_⟩
      have hx_eq : x (Function.update b k β) t = x b t := hagree _ _ _ (fun s hs => by
          rw [Function.update_of_ne (by omega)])
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · have hl : loss d m (Function.update b k β) t = loss d m b t := by
          simp [loss, Function.update_of_ne (show t ≠ k by omega)]
        show 0 ≤ ∫ ω, expertDot (x (Function.update b k β) t ω)
          (loss d m (Function.update b k β) t) ∂μ
        rw [hx_eq, hl]; exact hb t h
      · subst h
        show 0 ≤ ∫ ω, expertDot (x (Function.update b t β) t ω)
          (loss d m (Function.update b t β) t) ∂μ
        rw [hx_eq]; exact hβ
  obtain ⟨b, hb⟩ := hchoice m
  obtain ⟨istar, hilt, hibits⟩ := exists_bits b m
  have hid : istar < d := lt_of_lt_of_le hilt hpow
  let i0 : Fin d := ⟨istar, hid⟩
  set ℓ := loss d m b with hℓ
  set C := sSup (compPart T ℓ '' stdSimplex ℝ (Fin d)) with hC
  let A : Ω → ℝ := fun ω => ∑ t ∈ Finset.range T,
    (expertDot (x b t ω) (ℓ t) + expertDot (x b (t+1) ω) (ℓ t))
  have hfun : (fun ω => expertRegret T ℓ (fun t => (response learner ℓ t ω).val)) =
      fun ω => A ω + C := funext fun ω => regret_eq hd0 T _ _
  have hAint : Integrable A μ :=
    integrable_finsetSum _ (fun t _ => (hdot_int b t _).add (hdot_int b (t+1) _))
  refine ⟨ℓ, fun t _ i => loss_mem d m b t i, ?_, ?_⟩
  · rw [hfun]; exact hAint.add (integrable_const _)
  rw [hfun, integral_add hAint (integrable_const _), integral_const, hfloor]
  simp only [probReal_univ, one_smul]
  have hCge : compPart T ℓ (Pi.single i0 1) ≤ C :=
    le_csSup (compPart_bdd T ℓ) ⟨_, single_mem_stdSimplex ℝ i0, rfl⟩
  have hAeq : ∫ ω, A ω ∂μ = ∑ t ∈ Finset.range T,
      (E b t + ∫ ω, expertDot (x b (t+1) ω) (ℓ t) ∂μ) := by
    simp only [A]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro t _
      rw [integral_add (hdot_int b t _) (hdot_int b (t+1) _)]
    · intro t _
      exact (hdot_int b t _).add (hdot_int b (t+1) _)
  have hterm : ∀ t ∈ Finset.range T, (if t < m then (1:ℝ) else 0) ≤
      (E b t + ∫ ω, expertDot (x b (t+1) ω) (ℓ t) ∂μ) + -(2 * expertDot (Pi.single i0 1) (ℓ t)) := by
    intro t _
    rw [dot_single]
    by_cases htm : t < m
    · rw [if_pos htm]
      have h1 := hb t htm
      have h2 : -1 ≤ ∫ ω, expertDot (x b (t+1) ω) (ℓ t) ∂μ := by
        have := integral_mono (integrable_const (-1:ℝ)) (hdot_int b (t+1) (ℓ t))
          (fun ω => dot_ge _ _ (hx_mem _ _ _) (fun i => (loss_mem d m b t i).1))
        simpa using this
      have h3 : ℓ t i0 = -1 := by
        simp [hℓ, loss, htm, sgn, i0, hibits t htm]
      rw [h3]; linarith
    · rw [if_neg htm]
      have h0 : ℓ t = 0 := by simp [hℓ, loss, htm]
      simp only [E, ← hℓ, h0, dot_zero, integral_zero, Pi.zero_apply]
      norm_num
  have hsum : ∑ t ∈ Finset.range T, (if t < m then (1:ℝ) else 0) = m := by
    rw [Finset.sum_boole]
    have : (Finset.range T).filter (fun t => t < m) = Finset.range m := by
      ext t; simp; omega
    rw [this, Finset.card_range]
  have key := Finset.sum_le_sum hterm
  rw [hsum, Finset.sum_add_distrib, ← hAeq] at key
  have hCdef : compPart T ℓ (Pi.single i0 1) =
      ∑ t ∈ Finset.range T, -(2 * expertDot (Pi.single i0 1) (ℓ t)) := rfl
  push_cast
  linarith

end MinimaxAltRegret.Main.ThmA

open MinimaxAltRegret.Main in
theorem solution :
  ∀ (d T : ℕ), 2 ≤ d → Real.log (d : ℝ) / Real.log 2 ≤ (T : ℝ) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (learner : HistoryLearner (ExpertAction d) (ExpertVector d) Ω),
    ∃ ℓ : ℕ → ExpertVector d, expertLosses d T ℓ ∧
      Integrable (fun ω => expertRegret T ℓ
        (fun t => (response learner ℓ t ω).val)) μ ∧
      (⌊Real.log (d : ℝ) / Real.log 2⌋ : ℤ) ≤
        ∫ ω, expertRegret T ℓ (fun t => (response learner ℓ t ω).val) ∂μ :=
  MinimaxAltRegret.Main.ThmA.thm31
