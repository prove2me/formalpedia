-- Prove2me | solution 1 for GlobalTheory.T.grid_invariance_of_rank_one_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:25:10.718535+00:00
-- url     : https://prove2.me/submissions/ae4a6613-ea5f-43cb-a161-835c97bc760b

import Mathlib
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_cd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwoStatement
import Theorems.hex_2d.hex_a6.Thm_GlobalTheory_LeviCut_GridProof_comm_off
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_LeviCut_GridProof_commute_diag_rootP
import Theorems.hex_67.hex_cf.Thm_GlobalTheory_LeviCut_GridProof_commute_proj_proj
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_LeviCut_GridProof_fill
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_LeviCut_GridProof_grid_succ
import Theorems.hex_35.hex_5f.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid
import Theorems.hex_49.hex_cb.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid_pair
import Theorems.hex_20.hex_07.Thm_GlobalTheory_LeviCut_GridProof_keeps_mul
import Theorems.hex_65.hex_a7.Thm_GlobalTheory_LeviCut_GridProof_keeps_one
import Theorems.hex_c8.hex_32.Thm_GlobalTheory_LeviCut_GridProof_keeps_pair_row
import Theorems.hex_b4.hex_0e.Thm_GlobalTheory_LeviCut_GridProof_keeps_pair_twist
import Theorems.hex_c7.hex_db.Thm_GlobalTheory_LeviCut_GridProof_keeps_rootP_far
import Theorems.hex_84.hex_53.Thm_GlobalTheory_LeviCut_GridProof_keeps_rows_pair
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_LeviCut_GridProof_zero_of_comm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open GlobalTheory.LeviCut
noncomputable section
namespace GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
lemma keeps_prod {P : W → Prop} (l : List (Module.End ℚ W)) (h : ∀ f ∈ l, Keeps P f) : Keeps P l.prod := by
  induction l with
  | nil => simpa using keeps_one P
  | cons f l ih =>
    rw [List.prod_cons]
    exact keeps_mul (h f (by simp)) (ih fun g hg => h g (by simp [hg]))
end GlobalTheory.LeviCut.GridProof
end
end
section
open GlobalTheory.LeviCut
noncomputable section
namespace GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
lemma keeps_range' {P : W → Prop} (h : ℕ → Module.End ℚ W) (s n : ℕ)
    (hm : ∀ m, s ≤ m → m < s + n → Keeps P (h m)) : Keeps P ((List.range' s n).map h).prod := by
  refine keeps_prod _ fun f hf => ?_
  obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hf
  rw [List.mem_range'_1] at hm'
  exact hm m hm'.1 hm'.2
end GlobalTheory.LeviCut.GridProof
end
end
section
open GlobalTheory.LeviCut
noncomputable section
namespace GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
lemma keeps_range'_pair {P : W → Prop} (h : ℕ → Module.End ℚ W) (k : ℕ) (hpair : Keeps P (h k * h (k + 1))) :
    ∀ n s, s ≤ k → k + 1 < s + n → (∀ m, s ≤ m → m < s + n → m ≠ k → m ≠ k + 1 → Keeps P (h m)) →
      Keeps P ((List.range' s n).map h).prod := by
  intro n
  induction n with
  | zero => intro s hs hn; omega
  | succ n ih =>
    intro s hs hn hm
    rw [List.range'_succ, List.map_cons, List.prod_cons]
    by_cases hsk : s = k
    · subst hsk
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [List.range'_succ, List.map_cons, List.prod_cons, ← mul_assoc]
      exact keeps_mul hpair (keeps_range' h _ _ fun m h1 h2 => hm m (by omega) (by omega) (by omega) (by omega))
    · exact keeps_mul (hm s le_rfl (by omega) hsk (by omega))
        (ih (s + 1) (by omega) (by omega) fun m h1 h2 h3 h4 => hm m (by omega) (by omega) h3 h4)
end GlobalTheory.LeviCut.GridProof
end
end
section
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory.LeviCut.GridProof
theorem GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo (h1 : RankOne) (h2 : RankTwo) : GridInv := by
  intro W _ _ a b K D hD hB T hT
  have hcommG : ∀ c < a + b, Commute (D c c) (gridP D K a b a) := by
    intro c hc
    refine Commute.list_prod_right _ _ fun f hf => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_reverse, List.mem_range] at hi
    refine Commute.list_prod_right _ _ fun f hf => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_range'_1] at hj
    exact commute_diag_rootP hD K hc (by omega) (by omega)
  have hZ : ∀ c < a + b, D c c (gridP D K a b a T) = 0 :=
    fun c hc => zero_of_comm (hcommG c hc) (hT c hc c hc Iff.rfl)
  have hup : ∀ k, k + 1 < a + b → D k (k + 1) (gridP D K a b a T) = 0 := by
    intro k hk
    rcases lt_trichotomy (k + 1) a with hka | hka | hka
    ·
      have hT0 : PZ (a + b) D k T := ⟨fun c hc => hT c hc c hc Iff.rfl, hT k (by omega) (k + 1) hk (by omega)⟩
      refine (keeps_grid_pair (P := PZ (a + b) D k) (fun i => rowP D K i a b) k ?_ a (by omega) ?_ T hT0).2
      · exact keeps_rows_pair (rootP D K (k + 1)) (rootP D K k) b a
          (fun j hj1 hj2 => keeps_pair_twist hD hB h2 (by omega) (by omega))
          fun j j' h1 h2 h3 h4 h5 => commute_proj_proj
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) _ _ _ _
      · intro m hm hmk hmk'
        exact keeps_range' _ _ _ fun j h1 h2 =>
          keeps_rootP_far hD K hk (by omega) (by omega) hmk hmk' (by omega) (by omega)
    ·
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      subst hka
      have e : gridP D K (k + 1) (b' + 1) (k + 1) =
          rootP D K k (k + 1) * (rowP D K k (k + 1 + 1) b' * gridP D K (k + 1) (b' + 1) k) := by
        unfold gridP
        rw [grid_succ]
        unfold rowP
        rw [List.range'_succ, List.map_cons, List.prod_cons, mul_assoc]
      have hcommR : ∀ c < k + 1 + (b' + 1), Commute (D c c) (rowP D K k (k + 1 + 1) b') := by
        intro c hc
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_range'_1] at hj
        exact commute_diag_rootP hD K hc (by omega) (by omega)
      have hcommG' : ∀ c < k + 1 + (b' + 1), Commute (D c c) (gridP D K (k + 1) (b' + 1) k) := by
        intro c hc
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_reverse, List.mem_range] at hi
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_range'_1] at hj
        exact commute_diag_rootP hD K hc (by omega) (by omega)
      have hU : ∀ c < k + 1 + (b' + 1),
          D c c ((rowP D K k (k + 1 + 1) b' * gridP D K (k + 1) (b' + 1) k) T) = 0 := by
        intro c hc
        rw [Module.End.mul_apply]
        exact zero_of_comm (hcommR c hc) (zero_of_comm (hcommG' c hc) (hT c hc c hc Iff.rfl))
      have := (h1 W (k + 1 + (b' + 1)) K D hD hB k (k + 1) (by omega) hk (by omega) _
        (hU k (by omega)) (hU (k + 1) hk)).1
      have e0 : k + 1 - k - 1 = 0 := by omega
      rw [e, Module.End.mul_apply]
      simpa only [rootP, e0] using this
    ·
      have hT0 : PZ (a + b) D k T := ⟨fun c hc => hT c hc c hc Iff.rfl, hT k (by omega) (k + 1) hk (by omega)⟩
      refine (keeps_grid (P := PZ (a + b) D k) (fun i => rowP D K i a b) a (fun i hi => ?_) T hT0).2
      exact keeps_range'_pair _ k (keeps_pair_row hD hB h2 hk (by omega)) b a (by omega) (by omega)
        fun m hm1 hm2 h3 h4 => keeps_rootP_far hD K hk (by omega) (by omega) (by omega) (by omega) h3 h4
  have hdown : ∀ k, k + 1 < a + b → D (k + 1) k (gridP D K a b a T) = 0 := fun k hk =>
    (h1 W (a + b) K D hD hB k (k + 1) (by omega) hk (by omega) _ (hZ k (by omega)) (hZ (k + 1) hk)).2 (hup k hk)
  exact fill hD _ hZ hup hdown
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.LeviCut.RankOne → GlobalTheory.LeviCut.RankTwo → GlobalTheory.LeviCut.GridInv := by
  first | exact @GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo | exact GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo | (intros; apply GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo <;> assumption)
