-- Prove2me | solution 1 for ApproxNashSet.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:18:38.803007+00:00
-- url     : https://prove2.me/submissions/ea37e4a3-b6a6-43ed-992e-5cc6837456c3

import Mathlib
import Definitions.hex_c3.hex_8d.Def_ApproxNashSet_Model
import Definitions.hex_3d.hex_3f.Def_ApproxNashSet_Algorithm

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

theorem g_convex_le {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (i : ι) (x y : Joint n)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    g n f i (a • x + b • y) ≤ a • g n f i x + b • g n f i y := by
  refine ⟨le_of_eq ?_, le_of_eq ?_, ?_⟩
  · funext j k; simp [g, minus]
  · funext j k; simp [g, minus]; ring
  · have := (hf i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simpa [g] using this

theorem S_of_PIn {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (i : ι) (X : Set (Joint n))
    (hXc : Convex ℝ X) (G : Set (Joint n)) (hG : G ⊆ X) :
    ∀ c ∈ PIn (g n f i) G, ∃ x ∈ X, g n f i x ≤ c := by
  have hS : Convex ℝ {c : Obj n i | ∃ x ∈ X, g n f i x ≤ c} := by
    rintro c1 ⟨x1, hx1, h1⟩ c2 ⟨x2, hx2, h2⟩ a b ha hb hab
    refine ⟨a • x1 + b • x2, hXc hx1 hx2 ha hb hab, ?_⟩
    calc g n f i (a • x1 + b • x2) ≤ a • g n f i x1 + b • g n f i x2 :=
          g_convex_le f hf i x1 x2 a b ha hb hab
      _ ≤ a • c1 + b • c2 := add_le_add (smul_le_smul_of_nonneg_left h1 ha)
          (smul_le_smul_of_nonneg_left h2 hb)
  have hsub : g n f i '' G ⊆ {c : Obj n i | ∃ x ∈ X, g n f i x ≤ c} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hG hx, le_refl _⟩
  rintro c ⟨c1, hc1, d, hd, rfl⟩
  obtain ⟨x, hx, hle⟩ := convexHull_min hsub hS hc1
  exact ⟨x, hx, hle.trans (le_add_of_nonneg_right hd)⟩

theorem lemma_4_10 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (X : Set (Joint n)) (V : Finset (Joint n))
    (hV : V.Nonempty) (hX : X = convexHull ℝ (↑V : Set (Joint n)))
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (R : Run n f X V ε₁ ε₂) (i : ι) :
    argMin (g n f i) X ⊆ ⋃ j, convProj (g n f i) X (R.F i j) ∧
      (⋃ j, convProj (g n f i) X (R.F i j)) ⊆ epsArgMin (g n f i) X (cbar n i) ε₁ := by
  have hXc : Convex ℝ X := hX ▸ convex_convexHull ℝ _
  constructor
  · rintro x ⟨hx, hpar⟩
    have hmem : g n f i x ∈ upperImage (g n f i) X :=
      ⟨g n f i x, ⟨x, hx, rfl⟩, 0, (le_refl (0 : Obj n i)), add_zero _⟩
    obtain ⟨p, hp, hpx⟩ := R.step1 i hmem
    have hpe : p = ((minus n i x, -minus n i x, f i x + ε₁) : Obj n i) := by
      have : p = g n f i x + ε₁ • cbar n i := by rw [← hpx]; simp
      rw [this]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [g, cbar]
    rw [hpe] at hp
    obtain ⟨yh, hyh⟩ := exists_minimal_on_fibre f i (R.Xbar i) (minus n i x) _ hp
    have hyPIn := hyh.1
    obtain ⟨xt, hxt, hle⟩ := S_of_PIn f hf i X hXc _ (R.Xbar_subset i) _ hyPIn
    obtain ⟨hl1, hl2, hl3⟩ := hle
    have hmx : minus n i xt = minus n i x := by
      funext j k
      have e1 := hl1 j k
      have e2 := hl2 j k
      simp [g] at e1 e2
      linarith
    have hfx : f i x ≤ f i xt := by
      by_contra hlt
      push Not at hlt
      have : g n f i x - g n f i xt ∈ {d : Obj n i | 0 ≤ d} \ {0} := by
        refine ⟨?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · intro j k; simp [g, hmx]
          · intro j k; simp [g, hmx]
          · simp [g]; linarith
        · intro h0
          have := congrArg (fun d => d.2.2) h0
          simp [g] at this
          linarith
      have hin : g n f i xt ∈ ((fun d => g n f i x - d) '' ({d : Obj n i | 0 ≤ d} \ {0})) ∩
          g n f i '' X := by
        refine ⟨⟨_, this, by simp⟩, xt, hxt, rfl⟩
      rw [hpar] at hin
      exact hin
    have hxy : g n f i x ≤ ((minus n i x, -minus n i x, yh) : Obj n i) := by
      refine ⟨le_refl _, le_refl _, ?_⟩
      have : f i xt ≤ yh := by simpa [g] using hl3
      simp [g]; linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (R.F_cover i hyh)
    exact Set.mem_iUnion.2 ⟨j, hx, _, hj, hxy⟩
  · intro x hx
    obtain ⟨j, hxj, y, hyF, hxy⟩ := Set.mem_iUnion.1 hx
    refine ⟨hxj, ?_⟩
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨⟨d, ⟨hd0, hdne⟩, rfl⟩, x', hx', hx'eq⟩
    have hmem : g n f i x' ∈ upperImage (g n f i) X :=
      ⟨g n f i x', ⟨x', hx', rfl⟩, 0, (le_refl (0 : Obj n i)), add_zero _⟩
    obtain ⟨p, hp, hpx⟩ := R.step1 i hmem
    have hpe : p = g n f i x' + ε₁ • cbar n i := by rw [← hpx]; simp
    have hymin := R.F_minimal i j hyF
    have hsum : p + d = g n f i x := by
      rw [hpe]
      have : g n f i x' = g n f i x - ε₁ • cbar n i - d := by simpa using hx'eq
      rw [this]; abel
    have hpd : p + d ∈ PIn (g n f i) (↑(R.Xbar i) : Set (Joint n)) := by
      obtain ⟨c, hc, d', hd', rfl⟩ := hp
      exact ⟨c, hc, d' + d, (add_nonneg hd' hd0 : (0:Obj n i) ≤ d' + d), by simp [add_assoc]⟩
    have h1 : p + d = y := hymin.2 _ hpd (hsum ▸ hxy)
    have h2 : p = y := hymin.2 _ hp (by rw [← h1]; exact le_add_of_nonneg_right hd0)
    apply hdne
    rw [h2] at h1
    exact (add_eq_left.1 h1)

end ApproxNashSet

open ApproxNashSet

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (X : Set (Joint n)) (V : Finset (Joint n))
    (hV : V.Nonempty) (hX : X = convexHull ℝ (↑V : Set (Joint n)))
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (R : Run n f X V ε₁ ε₂) (i : ι) :
    argMin (g n f i) X ⊆ ⋃ j, convProj (g n f i) X (R.F i j) ∧
      (⋃ j, convProj (g n f i) X (R.F i j)) ⊆ epsArgMin (g n f i) X (cbar n i) ε₁ := by
  exact ApproxNashSet.lemma_4_10 f X V hV hX hf ε₁ ε₂ hε₁ hε₂ R i
