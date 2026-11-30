-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.crossing_budget_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:55:14.636952+00:00
-- url     : https://prove2.me/submissions/7ac04c27-0b98-41e4-ae39-a1e74192310c

import Mathlib
import Theorems.hex_0c.hex_a7.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction_exact

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace CBT

def tl (k : ℕ) (e : Fin (2 * k + 1)) : Fin (k + 2) :=
  ⟨if e.val < k + 1 then 0 else e.val - k, by split_ifs <;> omega⟩
def hd (k : ℕ) (e : Fin (2 * k + 1)) : Fin (k + 2) :=
  ⟨if e.val < k + 1 then e.val + 1 else e.val - k + 1, by split_ifs <;> omega⟩

def GG (k : ℕ) : DirectedGlobalMincut.Sampling.Graph (k + 2) (2 * k + 1) := ⟨tl k, hd k, Finset.univ⟩

def T0 (k : ℕ) : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun e => e.val < k + 1)
def T1 (k : ℕ) : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun e => e.val = 0 ∨ k + 1 ≤ e.val)
def SS (k : ℕ) : Finset (Fin (k + 2)) := Finset.univ.filter (fun v => v.val ≠ 0)

lemma tl_val (k : ℕ) (e : Fin (2 * k + 1)) :
    ((GG k).tail e).val = if e.val < k + 1 then 0 else e.val - k := rfl
lemma hd_val (k : ℕ) (e : Fin (2 * k + 1)) :
    ((GG k).head e).val = if e.val < k + 1 then e.val + 1 else e.val - k + 1 := rfl

lemma mkTree (k : ℕ) (R : Finset (Fin (2 * k + 1))) (h1 : ∀ a ∈ R, (GG k).head a ≠ 0)
    (h2 : ∀ v : Fin (k + 2), v ≠ 0 → ∃! a, a ∈ R ∧ (GG k).head a = v)
    (h3 : ∀ v : Fin (k + 2),
      Relation.ReflTransGen (fun x y => ∃ a ∈ R, (GG k).tail a = x ∧ (GG k).head a = y) 0 v) :
    IsTree (GG k) 0 R :=
  ⟨{ verts := Finset.univ, arcs := R, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := h1,
     inDeg_one := fun v _ hv => h2 v hv,
     reach := fun v _ => h3 v }, rfl, rfl, rfl⟩

lemma head_ne (k : ℕ) (a : Fin (2 * k + 1)) : (GG k).head a ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [hd_val] at this
  simp at this
  split_ifs at this <;> omega

lemma tree0 (k : ℕ) : IsTree (GG k) 0 (T0 k) := by
  apply mkTree
  · intro a _; exact head_ne k a
  · intro v hv
    have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    refine ⟨⟨v.val - 1, by omega⟩, ⟨by simp [T0]; omega, Fin.ext ?_⟩, ?_⟩
    · rw [hd_val]; simp; split_ifs <;> omega
    · rintro a ⟨ha, hav⟩
      simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have := congrArg Fin.val hav
      rw [hd_val, if_pos ha] at this
      exact Fin.ext (by simp; omega)
  · intro v
    by_cases hv : v.val = 0
    · rw [show v = 0 from Fin.ext hv]
    · refine Relation.ReflTransGen.single ⟨⟨v.val - 1, by omega⟩, by simp [T0]; omega, ?_, ?_⟩
      · apply Fin.ext; rw [tl_val]; simp; omega
      · apply Fin.ext; rw [hd_val]; simp; split_ifs <;> omega

lemma tree1 (k : ℕ) : IsTree (GG k) 0 (T1 k) := by
  apply mkTree
  · intro a _; exact head_ne k a
  · intro v hv
    have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    by_cases h1 : v.val = 1
    · refine ⟨0, ⟨by simp [T1], Fin.ext ?_⟩, ?_⟩
      · rw [hd_val]; simp; omega
      · rintro a ⟨ha, hav⟩
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have := congrArg Fin.val hav
        rw [hd_val] at this
        apply Fin.ext
        simp only [Fin.val_zero]
        split_ifs at this <;> omega
    · refine ⟨⟨k + v.val - 1, by omega⟩, ⟨by simp [T1]; omega, Fin.ext ?_⟩, ?_⟩
      · rw [hd_val]; simp; split_ifs <;> omega
      · rintro a ⟨ha, hav⟩
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have := congrArg Fin.val hav
        rw [hd_val] at this
        apply Fin.ext
        simp only
        split_ifs at this <;> omega
  · have step : ∀ j : ℕ, ∀ hj : j + 1 ≤ k + 1,
        Relation.ReflTransGen (fun x y => ∃ a ∈ T1 k, (GG k).tail a = x ∧ (GG k).head a = y) 0
          ⟨j + 1, by omega⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        refine Relation.ReflTransGen.single ⟨0, by simp [T1], ?_, ?_⟩
        · apply Fin.ext; rw [tl_val]; simp
        · apply Fin.ext; rw [hd_val]; simp
      | succ j ih =>
        intro hj
        refine (ih (by omega)).tail ⟨⟨k + 1 + j, by omega⟩, by simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_, ?_⟩
        · apply Fin.ext; rw [tl_val]
          show (if k + 1 + j < k + 1 then 0 else k + 1 + j - k) = j + 1
          rw [if_neg (by omega)]; omega
        · apply Fin.ext; rw [hd_val]
          show (if k + 1 + j < k + 1 then k + 1 + j + 1 else k + 1 + j - k + 1) = j + 1 + 1
          rw [if_neg (by omega)]; omega
    intro v
    by_cases hv : v.val = 0
    · rw [show v = 0 from Fin.ext hv]
    · have := step (v.val - 1) (by omega)
      have e : (⟨v.val - 1 + 1, by omega⟩ : Fin (k + 2)) = v := Fin.ext (by simp; omega)
      rw [e] at this; exact this

lemma entering (k : ℕ) : (GG k).enteringArcs (SS k) = T0 k := by
  ext e
  simp only [Digraph.enteringArcs, Finset.mem_filter, SS, T0, Finset.mem_univ, true_and]
  rw [tl_val, hd_val]
  constructor
  · rintro ⟨_, h1, _⟩
    by_contra h
    rw [if_neg h] at h1
    omega
  · intro h
    refine ⟨Finset.mem_univ e, ?_, ?_⟩
    · rw [if_pos h]; simp
    · rw [if_pos h]; omega

lemma cross0 (k : ℕ) : (T0 k ∩ (GG k).enteringArcs (SS k)).card = k + 1 := by
  rw [entering, Finset.inter_self]
  simp only [T0]
  rw [Fin.card_filter_val_lt]
  omega

lemma inter1 (k : ℕ) : T1 k ∩ T0 k = {0} := by
  ext e
  simp only [T1, T0, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact Fin.ext h1
    · omega
  · rintro rfl; simp

theorem tight (k t : ℕ) :
    ∃ (G : DirectedGlobalMincut.Sampling.Graph (k + 2) (2 * k + 1)) (T₀ T₁ : Finset (Fin (2 * k + 1)))
      (S : Finset (Fin (k + 2))),
      IsTree G 0 T₀ ∧ IsTree G 0 T₁ ∧ IsRootedCut 0 S ∧
      (T₀ ∩ G.enteringArcs S).card = k + 1 ∧ (T₁ ∩ G.enteringArcs S).card = 1 ∧
      ∀ κ : Finset (Fin (2 * k + 1)) → PMF (Finset (Fin (2 * k + 1))),
        (∀ T, IsTree G 0 T → ∀ T' ∈ (κ T).support, IsTree G 0 T') →
        (∀ T, IsTree G 0 T → ∀ e,
          ∑ T', ((κ T) T').toReal * incidence T' e = (incidence T e + incidence T₁ e) / 2) →
        ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
            ((T ∩ G.enteringArcs S).card : ℝ) = 1 + (2 : ℝ)⁻¹ ^ t * k := by
  refine ⟨GG k, T0 k, T1 k, SS k, tree0 k, tree1 k, ⟨⟨⟨1, by omega⟩, by simp [SS]⟩, by simp [SS]⟩,
    cross0 k, ?_, ?_⟩
  · rw [entering, inter1]; simp
  · intro κ hκT hκE
    obtain ⟨_, hmarg⟩ := iterated_marginal_contraction_exact (GG k) 0 (incidence (T1 k)) κ hκT hκE
      (T0 k) (tree0 k) t
    set μ := (fun μ => μ.bind κ)^[t] (PMF.pure (T0 k))
    have hc : ∀ T : Finset (Fin (2 * k + 1)), ((T ∩ (GG k).enteringArcs (SS k)).card : ℝ) =
        ∑ e ∈ (GG k).enteringArcs (SS k), incidence T e := by
      intro T
      unfold incidence
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hmarg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ e ∈ (GG k).enteringArcs (SS k), incidence (T1 k) e = 1 := by
      rw [← hc, entering, inter1]; simp
    have h0 : ∑ e ∈ (GG k).enteringArcs (SS k), incidence (T0 k) e = k + 1 := by
      rw [← hc, cross0]; push_cast; ring
    rw [h1, h0]
    ring

end CBT

theorem solution (k t : ℕ) :
    ∃ (G : DirectedGlobalMincut.Sampling.Graph (k + 2) (2 * k + 1)) (T₀ T₁ : Finset (Fin (2 * k + 1)))
      (S : Finset (Fin (k + 2))),
      IsTree G 0 T₀ ∧ IsTree G 0 T₁ ∧ IsRootedCut 0 S ∧
      (T₀ ∩ G.enteringArcs S).card = k + 1 ∧ (T₁ ∩ G.enteringArcs S).card = 1 ∧
      ∀ κ : Finset (Fin (2 * k + 1)) → PMF (Finset (Fin (2 * k + 1))),
        (∀ T, IsTree G 0 T → ∀ T' ∈ (κ T).support, IsTree G 0 T') →
        (∀ T, IsTree G 0 T → ∀ e,
          ∑ T', ((κ T) T').toReal * incidence T' e = (incidence T e + incidence T₁ e) / 2) →
        ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
            ((T ∩ G.enteringArcs S).card : ℝ) = 1 + (2 : ℝ)⁻¹ ^ t * k :=
  CBT.tight k t
