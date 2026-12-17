-- Prove2me | solution 1 for StableFairRandom.theorem_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:33:22.826026+00:00
-- url     : https://prove2.me/submissions/0a3510c3-2cd0-4ed6-8e1a-712431420217

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak
import Theorems.hex_78.hex_11.Thm_StableFairRandom_theorem_3_4
import Theorems.hex_25.hex_37.Thm_StableFairRandom_theorem_3_8
import Theorems.hex_28.hex_37.Thm_StableFairRandom_lemma_3_6
import Theorems.hex_d3.hex_1b.Thm_StableFairRandom_proposition_3_5
open StableFairRandom ConstrainedTrading
private theorem properties {A : Type*} [Fintype A] [DecidableEq A]
    (q : ℕ) (hq : 0 < q) (g : (A → ℤ) → WithBot ℝ)
    (hg : MNatConcave g) (hg0 : g 0 = 0) (hb : DomInBox q g) :
    (IsChoiceFunction (inducedChoice g) ∧ IsBoundedCF q (inducedChoice g) ∧
      IsContinuousCF (inducedChoice g) ∧ IsPersistentCF (inducedChoice g) ∧
      IsConsistentCF (inducedChoice g)) ∧ IsSizeMonotoneCF (inducedChoice g) := by
  classical
  have h0 : g 0 ≠ ⊥ := by simp [hg0]
  obtain ⟨hc, ht, hk, hp, hs⟩ := lemma_3_6 q hq g hg h0 hb
  refine ⟨⟨hc, ?_, ht, hp, hk⟩, hs⟩
  intro x hx a
  let y := inducedChoice g x
  have hy : y ∈ fracChoice g x := (proposition_3_5 q hq g hg h0 hb x hx).2.1.1
  have hz : (0 : EReal) ≤ concaveExt g 0 := by
    apply le_sSup
    refine ⟨{0}, fun _ => 1, ?_, ?_⟩
    · simp [IsConvexRep]
    · simp [repValue, hg0]
      rfl
  have hval : (0 : EReal) ≤ concaveExt g y := hz.trans (hy.2.2 0 le_rfl hx)
  by_contra! h
  have hbot : concaveExt g y ≤ ⊥ := by
    apply sSup_le
    rintro _ ⟨S, w, hr, rfl⟩
    by_cases hd : ∀ z ∈ S, g z ≠ ⊥
    · have H : y a ≤ q := calc
        y a = _ := (hr.2.2 a).symm
        _ ≤ ∑ z ∈ S, w z * (q : ℝ) := Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast (hb z (hd z hz) a).2) (hr.1 z hz).le
        _ = q := by rw [← Finset.sum_mul, hr.2.1, one_mul]
      exact (not_lt_of_ge H h).elim
    · push Not at hd
      obtain ⟨z, hz, hgz⟩ := hd
      unfold repValue
      rw [← Finset.add_sum_erase _ _ hz, hgz]
      simp [WithBot.recBotCoe, EReal.coe_mul_bot_of_pos (hr.1 z hz)]
  exact (not_le_of_gt (show (⊥ : EReal) < 0 by simp)) (hval.trans hbot)

theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) :
    (∃ π, M.DSEAS π) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.workerLE a.1 b.1) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.firmLE a.1 b.1) := by
  classical
  obtain ⟨hq, hw, hf⟩ := hM
  have W := fun i => properties M.q hq (M.vW i) (hMN.1 i) (hw i).2 (hw i).1
  have F := fun j => properties M.q hq (M.vF j) (hMN.2 j) (hf j).2 (hf j).1
  obtain ⟨⟨π, hπ, _⟩, lat⟩ := theorem_3_4 M.agMarket M.q hq
    (fun i => (W i).1) (fun j => (F j).1)
  have eqv : M.agMarket.IsAGStable = M.DSEAS := funext fun x =>
    propext (theorem_3_8 M ⟨hq, hw, hf⟩ hMN x)
  exact eqv ▸ (And.intro (Exists.intro π hπ) (lat (fun i => (W i).2) (fun j => (F j).2)))
