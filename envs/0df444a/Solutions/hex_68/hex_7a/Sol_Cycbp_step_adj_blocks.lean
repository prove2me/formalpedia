-- Prove2me | solution 1 for Cycbp.step_adj_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:12:28.869662+00:00
-- url     : https://prove2.me/submissions/02ca11b8-261d-4fc4-9b9d-7200b6e784f0

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_f2.hex_a0.Thm_Cycbp_emod_inj
import Theorems.hex_97.hex_97.Thm_Cycbp_bval_inj
import Theorems.hex_49.hex_00.Thm_Cycbp_bval_last
import Theorems.hex_44.hex_49.Thm_Cycbp_bval_adj

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_inj (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : cv hk x = cv hk y) : x = y :=
  emod_inj hk hx0 hx1 hy0 hy1 ((cv_eq_iff hk).mp h)

end Coord

namespace Blk

theorem val_mem (b : Blk) {u : ℕ} (hu : u < b.len) : b.lo ≤ b.val u ∧ b.val u ≤ b.hi := by
  rcases b with ⟨s, up, len⟩
  dsimp only at hu
  cases up <;> simp only [lo, hi, val, Bool.false_eq_true, ite_false, ite_true] <;> omega

end Blk

theorem bval_mem : ∀ (bs : List Blk) (t : ℕ), t < btot bs → ∃ b ∈ bs, ∃ u < b.len, bval bs t = b.val u
  | [], t, h => by simp [btot] at h
  | b :: bs, t, h => by
    by_cases ht : t < b.len
    · exact ⟨b, by simp, t, ht, by simp [bval, ht]⟩
    · obtain ⟨b', hb', u, hu, e⟩ := bval_mem bs (t - b.len) (by simp only [btot] at h; omega)
      exact ⟨b', by simp [hb'], u, hu, by simp [bval, ht, e]⟩

theorem bval_zero {b : Blk} (bs : List Blk) (h : 1 ≤ b.len) : bval (b :: bs) 0 = b.s := by
  simp [bval, show 0 < b.len by omega, Blk.val]

end Cycbp

open Cycbp
set_option linter.unusedSimpArgs false
open SimpleGraph
universe u
variable {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}

/-- **Certificates from blocks.** A list of blocks inside one window of `k` consecutive integers,
pairwise disjoint, of total length `k`, whose jumps are edges, is a Hamiltonian path; so its two ends
are joined in the next round. -/
theorem solution (hk2 : 2 ≤ k) (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1)))
    (b : Blk) (bs : List Blk) (lo : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => G.Adj (cv hk c.last) (cv hk c'.s))) :
    (step k G).Adj (cv hk b.s) (cv hk (blast (b :: bs))) := by
  have range : ∀ t, t < k → lo ≤ bval (b :: bs) t ∧ bval (b :: bs) t < lo + k := by
    intro t ht
    obtain ⟨c, hc, u, hu, e⟩ := bval_mem (b :: bs) t (by omega)
    have := c.val_mem hu
    have := hwin c hc
    omega
  have hp : IsPathFn G k (fun t => cv hk (bval (b :: bs) t)) (cv hk (bval (b :: bs) 0))
      (cv hk (bval (b :: bs) (k - 1))) :=
    { pos := hk
      start := rfl
      stop := rfl
      adj := fun t ht => bval_adj hk hcyc _ hlen hjump t (by omega)
      inj := fun t₁ t₂ h₁ h₂ e => by
        have r1 := range t₁ h₁
        have r2 := range t₂ h₂
        exact bval_inj _ hdisj t₁ t₂ (by omega) (by omega)
          (cv_inj hk r1.1 r1.2 r2.1 r2.2 e) }
  have e0 := bval_zero bs (hlen b (by simp))
  have e1 := bval_last (b :: bs) hlen (by simp)
  rw [htot] at e1
  rw [e0, e1] at hp
  refine Or.inr ⟨fun e => ?_, hp.hasKPath⟩
  have := hp.inj 0 (k - 1) hk (by omega) (by rw [hp.start, hp.stop]; exact e)
  omega
