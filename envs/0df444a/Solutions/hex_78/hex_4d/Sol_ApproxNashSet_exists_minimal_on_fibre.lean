-- Prove2me | solution 1 for ApproxNashSet.exists_minimal_on_fibre
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:17:25.119839+00:00
-- url     : https://prove2.me/submissions/9371b4bb-d427-4822-be06-a465012a3ea5

import Mathlib
import Definitions.hex_c3.hex_8d.Def_ApproxNashSet_Model

open scoped Pointwise

namespace ApproxNashSet

theorem conv_snd_aux {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (i : ι) (G : Set (Joint n)) :
    ∀ c ∈ convexHull ℝ (g n f i '' G), c.2.1 = -c.1 := by
  have hconv : Convex ℝ {y : Obj n i | y.2.1 = -y.1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at *
    simp [Prod.smul_fst, Prod.smul_snd, hx, hy, smul_neg]
    abel
  intro c hc
  have : g n f i '' G ⊆ {y : Obj n i | y.2.1 = -y.1} := by
    rintro _ ⟨x, _, rfl⟩
    simp [g]
  exact convexHull_min this hconv hc

theorem fibre_aux {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (i : ι) (G : Set (Joint n)) (a : OthersStrat n i) (s : ℝ)
    (c d : Obj n i) (hc : c ∈ convexHull ℝ (g n f i '' G)) (hd : 0 ≤ d)
    (hle : c + d ≤ ((a, -a, s) : Obj n i)) : c.1 = a ∧ d.1 = 0 ∧ d.2.1 = 0 := by
  have h2 := conv_snd_aux f i G c hc
  obtain ⟨hle1, hle2, hle3⟩ := hle
  obtain ⟨hd1, hd2, hd3⟩ := hd
  have key : ∀ j k, c.1 j k = a j k ∧ d.1 j k = 0 ∧ d.2.1 j k = 0 := by
    intro j k
    have e1 : c.1 j k + d.1 j k ≤ a j k := hle1 j k
    have e2 : c.2.1 j k + d.2.1 j k ≤ -a j k := hle2 j k
    have e3 : c.2.1 j k = - c.1 j k := by rw [h2]; rfl
    have e4 : 0 ≤ d.1 j k := hd1 j k
    have e5 : 0 ≤ d.2.1 j k := hd2 j k
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨?_, ?_, ?_⟩ <;> (funext j k; simp [(key j k).1, (key j k).2.1, (key j k).2.2])

theorem exists_minimal_on_fibre {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (i : ι) (G : Finset (Joint n)) (a : OthersStrat n i) (t : ℝ)
    (ht : ((a, -a, t) : Obj n i) ∈ PIn (g n f i) (↑G : Set (Joint n))) :
    ∃ yhat : ℝ, ((a, -a, yhat) : Obj n i) ∈ MinSet (PIn (g n f i) (↑G : Set (Joint n))) := by
  have hfin : (g n f i '' (↑G : Set (Joint n))).Finite := G.finite_toSet.image _
  set K : Set (Obj n i) := {y | y ∈ convexHull ℝ (g n f i '' (↑G : Set (Joint n))) ∧ y.1 = a}
    with hK
  have hKc : IsCompact K := by
    have : K = convexHull ℝ (g n f i '' (↑G : Set (Joint n))) ∩ {y | y.1 = a} := rfl
    rw [this]
    exact (hfin.isCompact_convexHull (𝕜 := ℝ)).inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨c, hc, d, hd, hcd⟩ := ht
  have hle : c + d ≤ ((a, -a, t) : Obj n i) := le_of_eq hcd
  have hne : K.Nonempty := ⟨c, hc, (fibre_aux f i _ a t c d hc hd hle).1⟩
  obtain ⟨y0, hy0K, hmin⟩ := hKc.exists_isMinOn hne
    (continuous_snd.comp continuous_snd).continuousOn
  have hy0eq : y0 = ((a, -a, y0.2.2) : Obj n i) := by
    have h2 := conv_snd_aux f i _ y0 hy0K.1
    refine Prod.ext hy0K.2 (Prod.ext ?_ rfl)
    rw [h2, hy0K.2]
  refine ⟨y0.2.2, ?_⟩
  rw [← hy0eq]
  refine ⟨⟨y0, hy0K.1, 0, (le_refl (0 : Obj n i)), add_zero _⟩, ?_⟩
  intro y' ⟨c', hc', d', hd', hcd'⟩ hle'
  rw [← hcd'] at hle'
  rw [hy0eq] at hle'
  obtain ⟨h1, h2, h3⟩ := fibre_aux f i _ a _ c' d' hc' hd' hle'
  have hcK : c' ∈ K := ⟨hc', h1⟩
  have hge : y0.2.2 ≤ c'.2.2 := hmin hcK
  have hle3 : c'.2.2 + d'.2.2 ≤ y0.2.2 := hle'.2.2
  have hd3 : 0 ≤ d'.2.2 := hd'.2.2
  have hd30 : d'.2.2 = 0 := by linarith
  have hc3 : c'.2.2 = y0.2.2 := by linarith
  have hc2 := conv_snd_aux f i _ c' hc'
  rw [← hcd']
  have hdz : d' = 0 := Prod.ext h2 (Prod.ext h3 hd30)
  have hcz : c' = y0 := by
    rw [hy0eq]; exact Prod.ext h1 (Prod.ext (by rw [hc2, h1]) hc3)
  rw [hdz, hcz]; exact add_zero y0

end ApproxNashSet

open ApproxNashSet

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (i : ι) (G : Finset (Joint n)) (a : OthersStrat n i) (t : ℝ)
    (ht : ((a, -a, t) : Obj n i) ∈ PIn (g n f i) (↑G : Set (Joint n))) :
    ∃ yhat : ℝ, ((a, -a, yhat) : Obj n i) ∈ MinSet (PIn (g n f i) (↑G : Set (Joint n))) := by
  exact ApproxNashSet.exists_minimal_on_fibre f i G a t ht
