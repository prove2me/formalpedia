-- Prove2me | solution 1 for Cycbp.maxRunTime_ge
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:06:42.62247+00:00
-- url     : https://prove2.me/submissions/448f35ee-5e68-4895-93b6-5029ebb702e5

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_23.hex_03.Thm_Cycbp_tau_path
import Theorems.hex_fa.hex_ca.Thm_Cycbp_lemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- r(n,k) is the least `ρ` with `n + F ≤ (k−1)^ρ`. -/
theorem r_eq_clog (n k : ℕ) : r n k = Nat.clog (k - 1) (n + F k) := rfl

theorem r_le_iff {n k ρ : ℕ} (hk : 3 ≤ k) : r n k ≤ ρ ↔ n + F k ≤ (k - 1) ^ ρ := by
  rw [r_eq_clog]
  exact Nat.clog_le_iff_le_pow (by omega)

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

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

theorem runTime_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    runTime k (G.map f) = runTime k G := by
  unfold runTime
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, proc_map, (SimpleGraph.map_injective f).eq_iff]

end Cycbp

namespace Cycbp

open SimpleGraph

/-- `b² = F + 2b + 1`, i.e. `b² − F = 2k − 1`. -/
theorem sq_eq_F {k : ℕ} (hk5 : 5 ≤ k) : (k - 1) ^ 2 = F k + 2 * (k - 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 1) ^ 2 = j * j + 8 * j + 16 := by
    rw [show j + 5 - 1 = j + 4 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- **Lemma C, consequence.** `M_{C_k}(n) ≥ (k+1)/2` for every odd `k ≥ 5` and every `n ≥ k`
(place `L_k` on the first `k` of the `n` vertices; the other vertices are isolated). -/
theorem maxRunTime_ge_lollipop {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    (k + 1) / 2 ≤ maxRunTime k n := by
  have h := runTime_le_maxRunTime k ((lollipop k).map (Fin.castLEEmb hkn))
  rw [runTime_map] at h
  exact (lemmaC hk5 hodd).2.trans h

end Cycbp

open Cycbp

/-- **The lower half of the headline theorem.** For odd `k ≥ 5` and `n ≥ k`:
`max((k+1)/2, r(n,k)) ≤ M_{C_k}(n)`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    max ((k + 1) / 2) (r n k) ≤ maxRunTime k n := by
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  have hC := maxRunTime_ge_lollipop hk5 hodd hkn
  refine max_le hC ?_
  by_cases hn : 2 * (k - 1) ≤ n
  · rw [← tau_path hk5 hodd' hn]
    exact runTime_le_maxRunTime k (SimpleGraph.pathGraph n)
  · -- n ≤ 2k − 3: r(n,k) ≤ 2 ≤ (k+1)/2
    have h2 : r n k ≤ 2 := (r_le_iff (by omega)).mpr (by have := sq_eq_F hk5; omega)
    omega
