-- Prove2me | solution 1 for MixedPB.seq_phragmen_representation_can_be_one_over_n_of_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:27:41.31758+00:00
-- url     : https://prove2.me/submissions/2cb8ed92-bc66-4eec-811d-ee885da7ffa4

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation

set_option autoImplicit false

namespace MixedPB
namespace PhragRep

variable {n : ℕ} (hn : 0 < n)

/-- Project `y = 0` (cost 1) approved by everyone; project `a = 1` (cost `1/(2n)`) approved
by voter `0` only. Budget `1`. -/
noncomputable def inst : Instance n (Fin 2) where
  budget := 1
  approvals := fun i => if i = ⟨0, hn⟩ then {0, 1} else {0}
  cost := fun p => if p = 0 then 1 else 1 / (2 * (n : ℝ))
  n_pos := hn
  budget_pos := by norm_num
  cost_pos := fun p => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    split_ifs <;> positivity
  support_nonempty := fun p => ⟨⟨0, hn⟩, by fin_cases p <;> simp⟩

lemma npos (h : 0 < n) : (0 : ℝ) < n := by exact_mod_cast h

lemma sup0 : supporters (inst hn) 0 = Finset.univ := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_cases h : i = ⟨0, hn⟩ <;> simp [inst, h]

lemma sup1 : supporters (inst hn) 1 = {⟨0, hn⟩} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases h : i = ⟨0, hn⟩ <;> simp [inst, h]

lemma c0 : (inst hn).cost 0 = 1 := by simp [inst]
lemma c1 : (inst hn).cost 1 = 1 / (2 * (n : ℝ)) := by simp [inst]

lemma earned0 (t : ℝ) : phragmenEarned (inst hn) (fun _ => 0) 0 t = n * max 0 t := by
  unfold phragmenEarned; rw [sup0]; simp [Finset.sum_const]

lemma earned1 (t : ℝ) : phragmenEarned (inst hn) (fun _ => 0) 1 t = max 0 t := by
  unfold phragmenEarned; rw [sup1]; simp

lemma aff0 : AffordableAt (inst hn) 1 ∅ 0 := ⟨by simp, by simp [costSet, c0]⟩
lemma aff1 : AffordableAt (inst hn) 1 ∅ 1 := by
  refine ⟨by simp, ?_⟩
  simp only [costSet, Finset.sum_empty, zero_add, c1]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_one (by positivity)]; linarith

lemma exh1 : ExhaustiveAt (inst hn) 1 {1} := by
  intro p hp
  fin_cases p
  · simp only [costSet, Finset.sum_singleton]
    rw [c1, show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, c0]
    have : (0 : ℝ) < 1 / (2 * n) := by have := npos hn; positivity
    linarith
  · simp at hp

lemma from1 {ℓ ℓf : Fin n → ℝ} {U : Finset (Fin 2)}
    (h : SeqPhragmenRun (inst hn) 1 ℓ {1} ℓf U) : U = {1} := by
  cases h with
  | stop => rfl
  | step _ _ _ _ q _ haff =>
    exfalso
    have := exh1 hn q haff.1
    linarith [haff.2]

lemma run_any {ℓf : Fin n → ℝ} {U : Finset (Fin 2)}
    (h : SeqPhragmenRun (inst hn) 1 (fun _ => 0) ∅ ℓf U) : U = {1} := by
  have hn' := npos hn
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); have := (aff1 hn).2; linarith
    · have := hnone 1 (aff1 hn); rw [sup1] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    have hp : p = 1 := by
      by_contra hne
      have hp0 : p = 0 := by fin_cases p <;> simp_all
      subst hp0
      rw [earned0, c0] at ht
      have htv : t = 1 / n := by
        rcases le_total 0 t with h | h
        · rw [max_eq_right h] at ht; field_simp; linarith
        · rw [max_eq_left h] at ht; simp at ht
      have := hmin 1 (aff1 hn) (1 / (2 * n)) (by
        rw [htv]; apply div_lt_div_of_pos_left one_pos hn' (by linarith))
      rw [earned1, c1, max_eq_right (by positivity)] at this
      exact lt_irrefl _ this
    subst hp
    exact from1 hn (by simpa using hrest)

lemma run_exists : ∃ ℓf, SeqPhragmenRun (inst hn) 1 (fun _ => 0) ∅ ℓf {1} := by
  have hn' := npos hn
  have hstop : SeqPhragmenRun (inst hn) 1 (phragmenUpdate (inst hn) (fun _ => 0) 1 (1 / (2 * n)))
      {1} (phragmenUpdate (inst hn) (fun _ => 0) 1 (1 / (2 * n))) {1} :=
    SeqPhragmenRun.stop _ _ (Or.inl (exh1 hn))
  refine ⟨_, SeqPhragmenRun.step _ ∅ _ {1} 1 (1 / (2 * n)) (aff1 hn) ?_ ?_ (by simpa using hstop)⟩
  · rw [earned1, c1, max_eq_right (by positivity)]
  · intro q _ s hs
    fin_cases q
    · show phragmenEarned (inst hn) (fun _ => 0) 0 s < (inst hn).cost 0
      rw [earned0, c0]
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]
        have : s * n < 1 / 2 := by
          have h1 := mul_lt_mul_of_pos_right hs hn'
          have e : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
          linarith
        linarith
      · rw [max_eq_left h]; norm_num
    · show phragmenEarned (inst hn) (fun _ => 0) 1 s < (inst hn).cost 1
      rw [earned1, c1]
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]; exact hs
      · rw [max_eq_left h]; positivity

lemma rep1 : representedVoters (inst hn) {1} = {⟨0, hn⟩} := by
  ext i
  simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases h : i = ⟨0, hn⟩
  · simp [inst, h]
  · simp only [inst, if_false, h, iff_false]
    decide

lemma rep0 : representedVoters (inst hn) {0} = Finset.univ := by
  ext i
  simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_cases h : i = ⟨0, hn⟩ <;> simp [inst, h]

end PhragRep
end MixedPB

open MixedPB MixedPB.PhragRep in
theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      (∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → (representedVoters I Q).card = 1) ∧
      ∃ S : Finset (Fin m), costSet I S ≤ I.budget ∧ representedVoters I S = Finset.univ := by
  refine ⟨2, inst hn, ⟨{1}, run_exists hn⟩, ?_, ⟨{0}, ?_, rep0 hn⟩⟩
  · rintro Q ⟨ℓf, h⟩
    rw [run_any hn h, rep1]; rfl
  · simp [costSet, inst]
