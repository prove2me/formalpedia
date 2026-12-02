-- Prove2me | solution 1 for TuranStability.Furedi.key_ineq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:46:50.937805+00:00
-- url     : https://prove2.me/submissions/b2a3095f-93c0-4534-b49e-e276a881152b

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
variable {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
namespace Furedi
theorem _root_.solution (p : ℕ) : ∀ S : Finset W, (∀ t ⊆ S, ¬ G.IsNClique (p + 1) t) →
    ∃ f : W → ℕ, (∀ w ∈ S, f w < p) ∧ lhsCount G S f ≤ rhsCount S f := by
  induction p with
  | zero =>
    intro S hS
    have hSe : S = ∅ := by
      by_contra h
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h
      exact hS {a} (by simpa using ha) (isNClique_one.mpr ⟨a, rfl⟩)
    subst hSe
    exact ⟨fun _ => 0, by simp, by simp [lhsCount, rhsCount]⟩
  | succ p ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · subst hSe
      exact ⟨fun _ => 0, by simp, by simp [lhsCount, rhsCount]⟩
    classical
    obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S
      (fun u => ∑ v ∈ S, if G.Adj u v then 1 else 0) hSne
    set N := S.filter (G.Adj x) with hN
    set V₁ := S.filter (fun w => ¬ G.Adj x w) with hV₁
    have hNcl : ∀ t ⊆ N, ¬ G.IsNClique (p + 1) t := by
      intro t ht hcl
      have hxt : x ∉ t := fun h => by
        have := (Finset.mem_filter.mp (ht h)).2
        exact G.loopless.irrefl x this
      refine hS (insert x t) ?_ (hcl.insert fun b hb => (Finset.mem_filter.mp (ht hb)).2)
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxS
      · exact (Finset.mem_filter.mp (ht hy)).1
    obtain ⟨g, hg, hgle⟩ := ih N hNcl
    refine ⟨fun w => if G.Adj x w then g w + 1 else 0, ?_, ?_⟩
    · intro w hw
      by_cases h : G.Adj x w
      · simp only [h, ite_true]
        have := hg w (Finset.mem_filter.mpr ⟨hw, h⟩)
        omega
      · simp [h]
    set f : W → ℕ := fun w => if G.Adj x w then g w + 1 else 0 with hf
    have fN : ∀ u ∈ N, f u = g u + 1 := fun u hu => by
      simp [hf, (Finset.mem_filter.mp hu).2]
    have fV : ∀ u ∈ V₁, f u = 0 := fun u hu => by
      simp [hf, (Finset.mem_filter.mp hu).2]
    have split1 : ∀ F : W → ℕ, ∑ v ∈ S, F v = ∑ v ∈ N, F v + ∑ v ∈ V₁, F v :=
      fun F => (sum_filter_add_sum_filter_not _ _ _).symm
    have split2 : ∀ F : W → W → ℕ, ∑ u ∈ S, ∑ v ∈ S, F u v =
        ∑ u ∈ N, ∑ v ∈ N, F u v + ∑ u ∈ N, ∑ v ∈ V₁, F u v +
        ∑ u ∈ V₁, ∑ v ∈ N, F u v + ∑ u ∈ V₁, ∑ v ∈ V₁, F u v := by
      intro F
      calc ∑ u ∈ S, ∑ v ∈ S, F u v = ∑ u ∈ S, (∑ v ∈ N, F u v + ∑ v ∈ V₁, F u v) :=
            sum_congr rfl fun u _ => split1 _
        _ = _ := by rw [split1]; simp only [sum_add_distrib]; ring
    let A : W → W → ℕ := fun u v => if G.Adj u v then 1 else 0
    have hNN : ∑ u ∈ N, ∑ v ∈ N, ((if G.Adj u v then 1 else 0) +
        (if G.Adj u v ∧ f u = f v then 1 else 0)) = lhsCount G N g := by
      unfold lhsCount
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      rw [fN u hu, fN v hv]; simp
    have hNV : ∑ u ∈ N, ∑ v ∈ V₁, ((if G.Adj u v then 1 else 0) +
        (if G.Adj u v ∧ f u = f v then 1 else 0)) = ∑ u ∈ N, ∑ v ∈ V₁, A u v := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      rw [fN u hu, fV v hv]; simp [A]
    have hVN : ∑ u ∈ V₁, ∑ v ∈ N, ((if G.Adj u v then 1 else 0) +
        (if G.Adj u v ∧ f u = f v then 1 else 0)) = ∑ u ∈ V₁, ∑ v ∈ N, A u v := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      rw [fV u hu, fN v hv]; simp [A]
    have hVV : ∑ u ∈ V₁, ∑ v ∈ V₁, ((if G.Adj u v then 1 else 0) +
        (if G.Adj u v ∧ f u = f v then 1 else 0)) = 2 * ∑ u ∈ V₁, ∑ v ∈ V₁, A u v := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v hv => ?_
      rw [fV u hu, fV v hv]; simp [A]; split_ifs <;> simp
    have hNVc : ∑ u ∈ N, ∑ v ∈ V₁, A u v = ∑ u ∈ V₁, ∑ v ∈ N, A u v := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp [A, G.adj_comm]
    have hdeg : ∑ u ∈ V₁, ∑ v ∈ N, A u v + ∑ u ∈ V₁, ∑ v ∈ V₁, A u v ≤ #V₁ * #N := by
      rw [← sum_add_distrib]
      have : ∀ u ∈ V₁, ∑ v ∈ N, A u v + ∑ v ∈ V₁, A u v ≤ #N := by
        intro u hu
        rw [← split1 (A u), hN, card_filter]
        exact hxmax u (Finset.mem_filter.mp hu).1
      calc _ ≤ ∑ u ∈ V₁, #N := sum_le_sum this
        _ = _ := by simp
    have rNN : ∑ u ∈ N, ∑ v ∈ N, (if f u ≠ f v then 1 else 0) = rhsCount N g := by
      unfold rhsCount
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      rw [fN u hu, fN v hv]; simp
    have rNV : ∑ u ∈ N, ∑ v ∈ V₁, (if f u ≠ f v then 1 else 0) = #N * #V₁ := by
      rw [card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun u hu => ?_
      rw [one_mul, card_eq_sum_ones]
      refine sum_congr rfl fun v hv => ?_
      rw [fN u hu, fV v hv]; simp
    have rVN : ∑ u ∈ V₁, ∑ v ∈ N, (if f u ≠ f v then 1 else 0) = #V₁ * #N := by
      rw [card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun u hu => ?_
      rw [one_mul, card_eq_sum_ones]
      refine sum_congr rfl fun v hv => ?_
      rw [fV u hu, fN v hv]; simp
    have rVV : ∑ u ∈ V₁, ∑ v ∈ V₁, (if f u ≠ f v then 1 else 0) = 0 := by
      refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
      rw [fV u hu, fV v hv]; simp
    change lhsCount G S f ≤ rhsCount S f
    unfold lhsCount rhsCount
    rw [split2, split2 (fun u v => if f u ≠ f v then 1 else 0), hNN, hNV, hVN, hVV, rNN, rNV,
      rVN, rVV, hNVc]
    rw [mul_comm #N]
    linarith
end Furedi
