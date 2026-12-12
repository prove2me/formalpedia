-- Prove2me | solution 1 for MindUploadingTheory.MUT_task_constrained_cyclic_heat
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:09:52.523582+00:00
-- url     : https://prove2.me/submissions/4e12715b-d90f-4da3-a43c-428bc517f364

import Definitions.hex_f2.hex_61.Def_MUT_ThermalAccounting
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

open MindUploadingTheory

private theorem entropy_push {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (g : A → B) :
    MUT_entropyBits (MUT_pushLaw w g) =
      -(∑ a, w a * Real.log (MUT_pushLaw w g (g a))) / Real.log 2 := by
  unfold MUT_entropyBits
  change -(∑ b, (∑ a, if g a = b then w a else 0) * Real.log (MUT_pushLaw w g b)) / _ = _
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem erased_identity {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (_hn : ∑ x, p x = 1) (f : X → Y) :
    0 ≤ MUT_erasedBits p f ∧
    MUT_erasedBits p f =
      -(∑ x, p x * Real.log (p x / MUT_pushLaw p f (f x))) / Real.log 2 := by
  have hle (x : X) : p x ≤ MUT_pushLaw p f (f x) := by
    have h := Finset.single_le_sum (f := fun z => if f z = f x then p z else 0)
      (fun z _ => by split <;> [exact hp z; exact le_rfl]) (Finset.mem_univ x)
    rw [if_pos rfl] at h
    exact h
  have group : ∑ y, MUT_pushLaw p f y * Real.log (MUT_pushLaw p f y) =
      ∑ x, p x * Real.log (MUT_pushLaw p f (f x)) := by
    change ∑ y, (∑ x, if f x = y then p x else 0) * Real.log (MUT_pushLaw p f y) = _
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have ent (x : X) : p x * Real.log (p x / MUT_pushLaw p f (f x)) =
      p x * Real.log (p x) - p x * Real.log (MUT_pushLaw p f (f x)) := by
    rcases (hp x).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [Real.log_div hx.ne' (hx.trans_le (hle x)).ne', mul_sub]
  have heq : MUT_erasedBits p f =
      -(∑ x, p x * Real.log (p x / MUT_pushLaw p f (f x))) / Real.log 2 := by
    unfold MUT_erasedBits MUT_entropyBits
    simp_rw [ent]
    rw [group, Finset.sum_sub_distrib]
    ring
  refine ⟨?_, heq⟩
  rw [heq]
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro x _
  apply mul_nonpos_of_nonneg_of_nonpos (hp x)
  rcases (hp x).eq_or_lt with hx | hx
  · simp [← hx]
  · exact Real.log_nonpos (div_nonneg hx.le (hx.le.trans (hle x)))
      ((div_le_one (hx.trans_le (hle x))).mpr (hle x))

theorem solution {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (loss : X → Y → ℝ) (_hloss : ∀ x y, 0 ≤ loss x y)
    (ε c : ℝ) (hc : 0 < c)
    (hfeasible : ∃ f : X → Y, MUT_taskLoss p loss f ≤ ε) :
    ∃ fstar : X → Y,
      MUT_taskLoss p loss fstar ≤ ε ∧
      0 ≤ MUT_erasedBits p fstar ∧
      (∀ f : X → Y, MUT_taskLoss p loss f ≤ ε →
        MUT_erasedBits p fstar ≤ MUT_erasedBits p f) ∧
      (∀ (M : Type) [Fintype M] [DecidableEq M]
        (f : X → Y) (L : ℕ) (state : ℕ → X → M) (heat : ℕ → ℝ),
        MUT_taskLoss p loss f ≤ ε →
        MUT_thermalLedger p f c L state heat →
        c * MUT_erasedBits p fstar ≤ c * MUT_erasedBits p f ∧
        c * MUT_erasedBits p f ≤ ∑ t ∈ Finset.range L, heat t) := by
  classical
  let S : Finset (X → Y) := Finset.univ.filter fun f => MUT_taskLoss p loss f ≤ ε
  have hS : S.Nonempty := by
    obtain ⟨f, hf⟩ := hfeasible
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  obtain ⟨fstar, hstar, hbest⟩ := Finset.exists_min_image S (MUT_erasedBits p) hS
  have hmin (f : X → Y) (hf : MUT_taskLoss p loss f ≤ ε) :
      MUT_erasedBits p fstar ≤ MUT_erasedBits p f :=
    hbest f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  refine ⟨fstar, (Finset.mem_filter.mp hstar).2, (erased_identity p hp hn fstar).1, hmin, ?_⟩
  intro M _ _ f L state heat hf hledger
  refine ⟨mul_le_mul_of_nonneg_left (hmin f hf) hc.le, ?_⟩
  obtain ⟨hinit, ⟨out, hout, hfinal⟩, hstep⟩ := hledger
  let E (t : ℕ) := MUT_entropyBits (MUT_pushLaw p (state t))
  have h0 : E 0 = MUT_entropyBits p := by
    dsimp only [E]
    rw [entropy_push]
    simp [MUT_entropyBits, MUT_pushLaw, hinit.eq_iff]
  have hL : E L = MUT_entropyBits (MUT_pushLaw p f) := by
    dsimp only [E]
    rw [entropy_push, entropy_push p f]
    simp [MUT_pushLaw, hfinal, hout.eq_iff]
  have tel (n : ℕ) : ∑ t ∈ Finset.range n, (E t - E (t+1)) = E 0 - E n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    c * MUT_erasedBits p f = c * (E 0 - E L) := by rw [h0, hL]; rfl
    _ = ∑ t ∈ Finset.range L, c * (E t - E (t+1)) := by rw [← Finset.mul_sum, tel]
    _ ≤ ∑ t ∈ Finset.range L, heat t :=
      Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
