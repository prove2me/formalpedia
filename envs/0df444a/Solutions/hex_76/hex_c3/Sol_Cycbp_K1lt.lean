-- Prove2me | solution 1 for Cycbp.K1lt
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:22:40.806828+00:00
-- url     : https://prove2.me/submissions/aa8d231b-0f33-45ea-a670-0032662db548

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_94.hex_19.Thm_Cycbp_Jg_sig_adj
import Theorems.hex_11.hex_c0.Thm_Cycbp_JJ_blocks

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

/-- Cycle edges in any orientation and through the wrap, by representatives. -/
theorem JJ_cyc' (hk2 : 2 ≤ k) (j i : ℕ) {x y : ℤ}
    (h : y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact JJ_cyc hk2 j i x
  · exact (JJ_cyc hk2 j i y).symm
  · rw [← cv_add_k hk (x + 1 - k), show x + 1 - k + k = x + 1 by ring]
    exact JJ_cyc hk2 j i x
  · rw [← cv_add_k hk (y + 1 - k), show y + 1 - k + k = y + 1 by ring]
    exact (JJ_cyc hk2 j i y).symm

theorem sigF_cv (hk : 0 < k) (j : ℕ) (x : ℤ) : sigF hk j (cv hk x) = cv hk ((j : ℤ) - x) := by
  unfold sigF
  rw [cv_eq_iff, Int.sub_emod, cv_val, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]

theorem Jg_map_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) :
    (Jg k j).map (sig (by omega) j) = Jg k j := by
  have hk : 0 < k := by omega
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact (Jg_sig_adj hk2 hjk a b).mpr h
  · intro h
    refine ⟨sigF hk j u, sigF hk j v, ?_, sigF_sigF hk j u, sigF_sigF hk j v⟩
    rw [← Jg_sig_adj hk2 hjk, sigF_sigF, sigF_sigF]
    exact h

/-- **By σ.** The image under `σ : c_x ↦ c_{j-x}` of an edge of `J_i` is an edge of `J_i`. -/
theorem JJ_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) :
    (JJ k j i).Adj (cv (by omega) ((j : ℤ) - x)) (cv (by omega) ((j : ℤ) - y)) := by
  have hk : 0 < k := by omega
  have e := proc_map (sig hk j) (Jg k j) k i
  rw [Jg_map_sig hk2 hjk] at e
  rw [← sigF_cv hk j x, ← sigF_cv hk j y]
  change (proc k (Jg k j) i).Adj _ _
  rw [e, SimpleGraph.map_adj]
  exact ⟨_, _, h, rfl, rfl⟩

end J

section Use

variable {k : ℕ}

/-- `JJ_sig` with the images named. -/
theorem JJ_sig' (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y x' y' : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) (ex : x' = j - x) (ey : y' = j - y) :
    (JJ k j i).Adj (cv (by omega) x') (cv (by omega) y') := by
  rw [ex, ey]; exact JJ_sig hk2 hjk i h

end Use

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

theorem adjHub (hk2 : 2 ≤ k) {j g : ℕ} (H : HoldsHub k j g (by omega))
    {x y : ℤ} (h : HubP j g x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j g).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j g (Or.inl h)
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inr h)))

section StepK

variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))

include hk5 hg2 hj hjh H

/-- (K1), `a < a'` even, both `≤ N`: `↓[a,0], ↑[a+1,a'-1], x₀, ↓[2N+1,a']`. -/
theorem K1e_i {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u < v) (h2 : v ≤ (j : ℤ) + g)
    (pu : (u - g - 1) % 2 = 0) (pv : (v - g - 1) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) u) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨u, false, (u - g).toNat⟩
    [⟨u + 1, true, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩, ⟨(g : ℤ) - 1, false, 2 * g⟩,
      ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - v).toNat⟩]
    (-(g : ℤ)) u v (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a ≤ N < a'`, both even, `a' ≠ N+1`. -/
theorem K1e_ii {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u ≤ (j : ℤ) + g) (h2 : 2 - (g : ℤ) ≤ v)
    (h3 : v ≤ (g : ℤ) - 1) (pu : (u - g - 1) % 2 = 0) (pv : (v + g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) u) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨u, false, (u - g).toNat⟩
    [⟨u + 1, true, ((k : ℤ) - g - 1 - u).toNat⟩, ⟨-(g : ℤ), true, (v + g).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) - 1, false, ((g : ℤ) - v).toNat⟩]
    (-(g : ℤ)) u v (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `N+1 ≤ a < a'`, both even. -/
theorem K1e_iii {u v : ℤ} (h0 : -(g : ℤ) ≤ u) (h1 : u < v) (h2 : v ≤ (g : ℤ) - 1)
    (pu : (u + g) % 2 = 0) (pv : (v + g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) u) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨u, false, (u + g + 1).toNat⟩
    [⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩, ⟨u + 1, true, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) - 1, false, ((g : ℤ) - v).toNat⟩]
    (-(g : ℤ)) u v (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a < a'` odd, both `≤ N`: `↑[a',2N+1], ↓[a'-1,a+1], x₀, ↑[0,a]`. -/
theorem K1o_i {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u < v) (h2 : v ≤ (j : ℤ) + g)
    (pu : (u - g) % 2 = 0) (pv : (v - g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) v) (cv (by omega) u) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨v, true, ((k : ℤ) - g - v).toNat⟩
    [⟨-(g : ℤ), true, 2 * g⟩, ⟨v - 1, false, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) + 1, true, (u - g).toNat⟩]
    (-(g : ℤ)) v u (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a ≤ N-2 < N+2 ≤ a'`, both odd. -/
theorem K1o_ii {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u ≤ (j : ℤ) + g - 1) (h2 : 1 - (g : ℤ) ≤ v)
    (h3 : v ≤ (g : ℤ) - 1) (pu : (u - g) % 2 = 0) (pv : (v + g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) v) (cv (by omega) u) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨v, true, ((g : ℤ) - v).toNat⟩
    [⟨v - 1, false, (v + g).toNat⟩, ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - u).toNat⟩,
      ⟨(g : ℤ), true, 1⟩, ⟨(g : ℤ) + 1, true, (u - g).toNat⟩]
    (-(g : ℤ)) v u (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `N+2 ≤ a < a'`, both odd. -/
theorem K1o_iii {u v : ℤ} (h0 : 1 - (g : ℤ) ≤ u) (h1 : u < v) (h2 : v ≤ (g : ℤ) - 1)
    (pu : (u + g) % 2 = 1) (pv : (v + g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) v) (cv (by omega) u) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨v, true, ((g : ℤ) - v).toNat⟩
    [⟨v - 1, false, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩, ⟨(g : ℤ) + 1, true, k - 2 * g - 1⟩,
      ⟨-(g : ℤ), true, (u + g + 1).toNat⟩]
    (-(g : ℤ)) v u (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a' = N+1`: `z_{-1} z_q`, `q` odd, `N ≤ q ≤ 2N-1`:
`-1, L⁻, ↓[2N, q+1], x₀, ↓[N-1, 0], ↑[N, q]`. -/
theorem K1N {w : ℤ} (h0 : (g : ℤ) + 1 ≤ w) (h1 : w ≤ (j : ℤ) + g - 1) (pw : (w - g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ))) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨-(g : ℤ), true, 1⟩
    [⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) - 1, false, 2 * g - 1⟩, ⟨(g : ℤ) + 1, true, (w - g).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ)) w (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
    (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

end StepK

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
variable {k : ℕ}
variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))
include hk5 hg2 hj hjh H

/-- **(K1)**, ordered: `x < y` of equal colour in `I_g \ {x₀}`. -/
theorem solution {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hy1 : y ≤ (j : ℤ) + g) (hxg : x ≠ g) (hyg : y ≠ g)
    (hlt : x < y) (hb : ¬ BicP j x y) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hjk : j < k := by omega
  unfold BicP at hb
  rcases (by omega : (g : ℤ) + 1 ≤ x ∨ y ≤ (g : ℤ) - 1 ∨ (x ≤ (g : ℤ) - 1 ∧ (g : ℤ) + 1 ≤ y)) with
    hs | hs | hs
  · have hp : (x + y) % 2 = 0 := by omega
    clear hb
    rcases Int.emod_two_eq_zero_or_one (x - g) with h | h
    · exact (K1o_i hk5 hg2 hj hjh H hs hlt hy1 h (by omega)).symm
    · exact K1e_i hk5 hg2 hj hjh H hs hlt hy1 (by omega) (by omega)
  · have hp : (x + y) % 2 = 0 := by omega
    clear hb
    rcases Int.emod_two_eq_zero_or_one (x + g) with h | h
    · exact K1e_iii hk5 hg2 hj hjh H hx0 hlt hs h (by omega)
    · exact (K1o_iii hk5 hg2 hj hjh H (by omega) hlt hs h (by omega)).symm
  · have hp : (x + y) % 2 = 1 := by omega
    clear hb
    rcases Int.emod_two_eq_zero_or_one (y - g) with h | h
    · -- `a` odd
      by_cases hy : y = (j : ℤ) + g
      · rw [hy]
        exact (JJ_sig' (by omega) hjk (g + 1) (K1N hk5 hg2 hj hjh H (w := (j : ℤ) - x) (by omega)
          (by omega) (by omega)) (by ring) (by ring)).symm
      · exact K1o_ii hk5 hg2 hj hjh H hs.2 (by omega) (by omega) hs.1 h (by omega)
    · -- `a` even
      by_cases hx : x = -(g : ℤ)
      · rw [hx]; exact K1N hk5 hg2 hj hjh H hs.2 (by omega) h
      · exact (K1e_ii hk5 hg2 hj hjh H hs.2 hy1 (by omega) hs.1 (by omega) (by omega)).symm
