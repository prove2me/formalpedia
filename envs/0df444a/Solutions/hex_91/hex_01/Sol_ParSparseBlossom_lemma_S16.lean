-- Prove2me | solution 1 for ParSparseBlossom.lemma_S16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:11:03.848715+00:00
-- url     : https://prove2.me/submissions/9c9a7359-123b-4dd2-944d-e8f28686f148

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters
import Theorems.hex_16.hex_5c.Thm_ParSparseBlossom_proposition_S2
import Theorems.hex_62.hex_10.Thm_ParSparseBlossom_proposition_S12

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph

namespace LS13

lemma dle_mono {x : ℝ≥0∞} {r r' : ℝ} (h : DLE x r) (hr : r ≤ r') : DLE x r' :=
  ⟨h.1, h.2.trans hr⟩

lemma dle_tri {x y z : ℝ≥0∞} {r s : ℝ} (hxyz : x ≤ y + z) (hy : DLE y r) (hz : DLE z s) :
    DLE x (r + s) := by
  have hfin : y + z ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hy.1, hz.1⟩
  refine ⟨ne_top_of_le_ne_top hfin hxyz, ?_⟩
  calc x.toReal ≤ (y + z).toReal := ENNReal.toReal_mono hfin hxyz
    _ = y.toReal + z.toReal := ENNReal.toReal_add hy.1 hz.1
    _ ≤ r + s := add_le_add hy.2 hz.2

variable {V : Type*} (W : WGraph V) (d b : ℕ → ℝ)

lemma eIsol_succ (N : Set W.G.edgeSet) (j : ℕ) (hj : 1 ≤ j) :
    W.eIsol d b N (j + 1) = W.eIsol d b N j \
      {x | W.EIsolatedIn (W.eIsol d b N j) (d j / 2) (b j + d j / 2) x} := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rfl

lemma eIsol_mono {N N' : Set W.G.edgeSet} (h : N ⊆ N') : ∀ j, W.eIsol d b N j ⊆ W.eIsol d b N' j
  | 0 => h
  | 1 => h
  | (m + 2) => by
    intro x hx
    refine ⟨eIsol_mono h (m + 1) hx.1, ?_⟩
    intro hiso
    apply hx.2
    exact ⟨hx.1, fun e' he' => hiso.2 e' (eIsol_mono h (m + 1) he')⟩

lemma mem_succ_iff (N : Set W.G.edgeSet) (j : ℕ) (hj : 1 ≤ j) (e : W.G.edgeSet) :
    e ∈ W.eIsol d b N (j + 1) ↔ e ∈ W.eIsol d b N j ∧ ∃ e' ∈ W.eIsol d b N j,
      e' ∈ W.eball e (b j + d j / 2) ∧ e' ∉ W.eball e (d j / 2) := by
  rw [eIsol_succ W d b N j hj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    push Not at hc
    apply h2
    refine ⟨h1, fun e' he' => ?_⟩
    intro ⟨ha, hb⟩
    exact hb (hc e' he' ha)
  · rintro ⟨h1, e', he', ha, hb⟩
    refine ⟨h1, ?_⟩
    intro hiso
    exact hiso.2 e' he' ⟨ha, hb⟩

lemma exists_min [Finite W.G.edgeSet] (N : Set W.G.edgeSet) (k : ℕ) (e : W.G.edgeSet)
    (he : e ∈ W.eIsol d b N k) : ∃ N1 ⊆ N, N1 ∈ W.minimalConfigs d b k e := by
  obtain ⟨S0, hS0, hmin⟩ := WellFounded.has_min wellFounded_lt
    {S : Set W.G.edgeSet | S ⊆ N ∧ e ∈ W.eIsol d b S k} ⟨N, le_refl _, he⟩
  refine ⟨S0, hS0.1, hS0.2, fun N' hN' hN'e => ?_⟩
  exact hmin N' ⟨hN'.1.trans hS0.1, hN'e⟩ hN'

lemma ball_self (hpos : W.PosWeights) (e : W.G.edgeSet) (r : ℝ) (hr : 0 ≤ r) : e ∈ W.eball e r := by
  show DLE (W.edist e e) r
  rw [((proposition_S2 W hpos).1 e e).mpr rfl]
  exact ⟨ENNReal.zero_ne_top, by simpa using hr⟩

lemma part1 [Fintype V] (hpos : W.PosWeights) (hsc : ScaleSeq d b)
    (hsep : ∀ k, 1 ≤ k → 4 * b k + 3 * d k ≤ d (k + 1)) :
    ∀ k, 1 ≤ k → ∀ (e : W.G.edgeSet), ∀ N ∈ W.minimalConfigs d b k e,
      N ⊆ W.eball e (d k / 4) ∧ N.ncard = 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro e N hN
    have hNe : N = {e} := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx
        by_contra hxe
        apply hN.2 {e}
        · refine ⟨Set.singleton_subset_iff.mpr hN.1, fun h => hxe ?_⟩
          exact h hx
        · show e ∈ ({e} : Set W.G.edgeSet)
          rfl
      · rintro rfl
        exact hN.1
    rw [hNe]
    refine ⟨Set.singleton_subset_iff.mpr (ball_self W hpos e _ ?_), by simp⟩
    have := (hsc.2 1 le_rfl).1
    linarith
  | succ k hk ih =>
    intro e N hN
    have h1 := (mem_succ_iff W d b N k hk e).mp hN.1
    obtain ⟨he, e', he', hlink1, hlink2⟩ := h1
    obtain ⟨N1, hN1N, hN1⟩ := exists_min W d b N k e he
    obtain ⟨N2, hN2N, hN2⟩ := exists_min W d b N k e' he'
    have hU : N1 ∪ N2 = N := by
      by_contra hne
      have hss : N1 ∪ N2 ⊂ N := HasSubset.Subset.ssubset_of_ne (Set.union_subset hN1N hN2N) hne
      apply hN.2 (N1 ∪ N2) hss
      rw [mem_succ_iff W d b (N1 ∪ N2) k hk e]
      exact ⟨eIsol_mono W d b Set.subset_union_left k hN1.1,
        e', eIsol_mono W d b Set.subset_union_right k hN2.1, hlink1, hlink2⟩
    obtain ⟨ih1a, ih1b⟩ := ih e N1 hN1
    obtain ⟨ih2a, ih2b⟩ := ih e' N2 hN2
    have hS2 := proposition_S2 W hpos
    have hdk : 0 < d k := (hsc.2 k hk).1
    have hdmono : d k ≤ d (k + 1) := (hsc.1 k hk).1
    have hsepk := hsep k hk
    rw [← hU]
    constructor
    · intro x hx
      rcases hx with hx | hx
      · exact dle_mono (ih1a hx) (by linarith)
      · have hx2 : DLE (W.edist e' x) (d k / 4) := ih2a hx
        have hee : DLE (W.edist e e') (b k + d k / 2) := hlink1
        have := dle_tri (hS2.2.2 e e' x) hee hx2
        exact dle_mono this (by linarith)
    · have hdisj : Disjoint N1 N2 := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        apply hlink2
        have hA : DLE (W.edist e x) (d k / 4) := ih1a hx1
        have hB : DLE (W.edist x e') (d k / 4) := by
          rw [hS2.2.1 x e']
          exact ih2a hx2
        have := dle_tri (hS2.2.2 e x e') hA hB
        show DLE (W.edist e e') (d k / 2)
        exact dle_mono this (by linarith)
      rw [Set.ncard_union_eq hdisj (Set.toFinite N1) (Set.toFinite N2), ih1b, ih2b]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring

lemma decomp [Fintype V] (k : ℕ) (hk : 1 ≤ k) (e : W.G.edgeSet) (N : Set W.G.edgeSet)
    (hN : N ∈ W.minimalConfigs d b (k + 1) e) :
    ∃ e' ∈ W.eball e (b k + d k / 2), ∃ N1 ∈ W.minimalConfigs d b k e,
      ∃ N2 ∈ W.minimalConfigs d b k e', N = N1 ∪ N2 := by
  have h1 := (mem_succ_iff W d b N k hk e).mp hN.1
  obtain ⟨he, e', he', hlink1, hlink2⟩ := h1
  obtain ⟨N1, hN1N, hN1⟩ := exists_min W d b N k e he
  obtain ⟨N2, hN2N, hN2⟩ := exists_min W d b N k e' he'
  refine ⟨e', hlink1, N1, hN1, N2, hN2, ?_⟩
  by_contra hne
  have hss : N1 ∪ N2 ⊂ N :=
    HasSubset.Subset.ssubset_of_ne (Set.union_subset hN1N hN2N) (Ne.symm hne)
  apply hN.2 (N1 ∪ N2) hss
  rw [mem_succ_iff W d b (N1 ∪ N2) k hk e]
  exact ⟨eIsol_mono W d b Set.subset_union_left k hN1.1,
    e', eIsol_mono W d b Set.subset_union_right k hN2.1, hlink1, hlink2⟩

lemma M1_eq (e : W.G.edgeSet) : W.minimalConfigs d b 1 e = {{e}} := by
  ext N
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hN
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxe
      apply hN.2 {e}
      · refine ⟨Set.singleton_subset_iff.mpr hN.1, fun h => hxe ?_⟩
        exact h hx
      · show e ∈ ({e} : Set W.G.edgeSet)
        rfl
    · rintro rfl
      exact hN.1
  · rintro rfl
    refine ⟨rfl, fun N' hN' heN' => ?_⟩
    exact hN'.2 (Set.singleton_subset_iff.mpr heN')

lemma clusterProd_succ (A Λ Δ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    clusterProd A Λ Δ d b (k + 1) =
      (A * (1 + Λ * (b k + d k / 2)) ^ Δ) * (clusterProd A Λ Δ d b k) ^ 2 := by
  unfold clusterProd
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show m + 1 + 1 - 1 = m + 1 by omega, Finset.prod_range_succ', show m + 1 - 1 = m by omega,
    ← Finset.prod_pow]
  rw [mul_comm]
  congr 1
  all_goals first
    | simp; done
    | (refine Finset.prod_congr rfl (fun j hj => ?_)
       rw [show m + 1 + 1 - (j + 1) - 1 = m + 1 - j - 1 by omega, pow_succ, pow_mul])

lemma count_step [Fintype V] (k : ℕ) (hk : 1 ≤ k) (e : W.G.edgeSet) :
    (W.minimalConfigs d b (k + 1) e).ncard ≤
      ∑ e' ∈ (Set.toFinite (W.eball e (b k + d k / 2))).toFinset,
        (W.minimalConfigs d b k e).ncard * (W.minimalConfigs d b k e').ncard := by
  classical
  set B := (Set.toFinite (W.eball e (b k + d k / 2))).toFinset with hB
  have hsub : W.minimalConfigs d b (k + 1) e ⊆ ⋃ e' ∈ B,
      (fun p : Set W.G.edgeSet × Set W.G.edgeSet => p.1 ∪ p.2) ''
        (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e') := by
    intro N hN
    obtain ⟨e', he', N1, hN1, N2, hN2, rfl⟩ := decomp W d b k hk e N hN
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨e', by rw [hB, Set.Finite.mem_toFinset]; exact he', N1, N2, ⟨hN1, hN2⟩, rfl⟩
  calc (W.minimalConfigs d b (k + 1) e).ncard
      ≤ (⋃ e' ∈ B, (fun p : Set W.G.edgeSet × Set W.G.edgeSet => p.1 ∪ p.2) ''
          (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e')).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ∑ e' ∈ B, ((fun p : Set W.G.edgeSet × Set W.G.edgeSet => p.1 ∪ p.2) ''
          (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e')).ncard :=
        Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ e' ∈ B, (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e').ncard :=
        Finset.sum_le_sum (fun e' _ => Set.ncard_image_le (Set.toFinite _))
    _ = ∑ e' ∈ B, (W.minimalConfigs d b k e).ncard * (W.minimalConfigs d b k e').ncard := by
        simp only [Set.ncard_prod]

lemma part2 [Fintype V] (hpos : W.PosWeights) (hsc : ScaleSeq d b)
    (A Λ Δ : ℝ) (hloc : W.LocalityReal A Λ Δ) :
    ∀ k, 1 ≤ k → ∀ e : W.G.edgeSet,
      ((W.minimalConfigs d b k e).ncard : ℝ) ≤ clusterProd A Λ Δ d b k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro e
    rw [M1_eq W d b e, Set.ncard_singleton]
    unfold clusterProd
    simp
  | succ k hk ih =>
    intro e
    classical
    have hc := count_step W d b k hk e
    set B := (Set.toFinite (W.eball e (b k + d k / 2))).toFinset with hB
    have hc' : ((W.minimalConfigs d b (k + 1) e).ncard : ℝ) ≤
        ∑ e' ∈ B, ((W.minimalConfigs d b k e).ncard : ℝ) * ((W.minimalConfigs d b k e').ncard : ℝ) := by
      exact_mod_cast hc
    have hPk : 0 ≤ clusterProd A Λ Δ d b k := le_trans (Nat.cast_nonneg _) (ih e)
    have hR : 0 ≤ b k + d k / 2 := by
      have := hsc.2 k hk
      linarith
    have hBcard : (B.card : ℝ) ≤ A * (1 + Λ * (b k + d k / 2)) ^ Δ := by
      have h1 := hloc e (b k + d k / 2) hR
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h1
      exact h1
    calc ((W.minimalConfigs d b (k + 1) e).ncard : ℝ)
        ≤ ∑ e' ∈ B, ((W.minimalConfigs d b k e).ncard : ℝ) * ((W.minimalConfigs d b k e').ncard : ℝ) := hc'
      _ ≤ ∑ e' ∈ B, clusterProd A Λ Δ d b k * clusterProd A Λ Δ d b k :=
          Finset.sum_le_sum (fun e' _ => mul_le_mul (ih e) (ih e') (Nat.cast_nonneg _) hPk)
      _ = (B.card : ℝ) * (clusterProd A Λ Δ d b k) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, sq]
      _ ≤ (A * (1 + Λ * (b k + d k / 2)) ^ Δ) * (clusterProd A Λ Δ d b k) ^ 2 :=
          mul_le_mul_of_nonneg_right hBcard (sq_nonneg _)
      _ = clusterProd A Λ Δ d b (k + 1) := (clusterProd_succ d b A Λ Δ k hk).symm

end LS13

theorem LS15_bound {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (μ : PMF (Set W.G.edgeSet)) (pt : ℝ) (hμ : W.HasEdgeRate μ pt) (A Λ Δ : ℝ)
    (hloc : W.LocalityReal A Λ Δ) (dE bE : ℕ → ℝ) (hsc : ScaleSeq dE bE)
    (hsep : ∀ k, 1 ≤ k → 4 * bE k + 3 * dE k ≤ dE (k + 1)) :
    ∀ k, 1 ≤ k → ∀ e : W.G.edgeSet,
      μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k} ≤
        ENNReal.ofReal (pt ^ (2 ^ (k - 1)) * clusterProd A Λ Δ dE bE k) := by
  classical
  intro k hk e
  set M := W.minimalConfigs dE bE k e with hM
  set Mf := (Set.toFinite M).toFinset with hMf
  have hsub : {N | e ∈ W.eResid dE bE N k} ⊆ ⋃ N' ∈ Mf, {N : Set W.G.edgeSet | N' ⊆ N} := by
    intro N hN
    have h1 : e ∈ W.eIsol dE bE N k := proposition_S12 W hpos dE bE hsc N k hN
    obtain ⟨N1, hN1N, hN1⟩ := LS13.exists_min W dE bE N k e h1
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨N1, by rw [hMf, Set.Finite.mem_toFinset]; exact hN1, hN1N⟩
  have hsize : ∀ N' ∈ Mf, N'.ncard = 2 ^ (k - 1) := by
    intro N' hN'
    rw [hMf, Set.Finite.mem_toFinset] at hN'
    exact (LS13.part1 W dE bE hpos hsc hsep k hk e N' hN').2
  have hcount : ((Mf.card : ℕ) : ℝ) ≤ clusterProd A Λ Δ dE bE k := by
    have := LS13.part2 W dE bE hpos hsc A Λ Δ hloc k hk e
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at this
    exact this
  calc μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k}
      ≤ μ.toOuterMeasure (⋃ N' ∈ Mf, {N : Set W.G.edgeSet | N' ⊆ N}) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ N' ∈ Mf, μ.toOuterMeasure {N : Set W.G.edgeSet | N' ⊆ N} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ N' ∈ Mf, ENNReal.ofReal (pt ^ (2 ^ (k - 1))) := by
        apply Finset.sum_le_sum
        intro N' hN'
        have := hμ N'
        rw [hsize N' hN'] at this
        exact this
    _ = (Mf.card : ℝ≥0∞) * ENNReal.ofReal (pt ^ (2 ^ (k - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (pt ^ (2 ^ (k - 1)) * clusterProd A Λ Δ dE bE k) := by
        rcases le_or_gt 0 (pt ^ (2 ^ (k - 1))) with hx | hx
        · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hcount hx
        · rw [ENNReal.ofReal_of_nonpos hx.le, mul_zero]
          exact bot_le


namespace LS16

lemma eIsol_subset {V : Type*} (W : WGraph V) (d b : ℕ → ℝ) (N : Set W.G.edgeSet) :
    ∀ j, W.eIsol d b N j ⊆ N
  | 0 => le_refl _
  | 1 => le_refl _
  | (m + 2) => fun x hx => eIsol_subset W d b N (m + 1) hx.1

lemma geom2 : ∀ n : ℕ, (∑ j ∈ Finset.range n, 2 ^ j) + 1 = 2 ^ n
  | 0 => by simp
  | (n + 1) => by
    rw [Finset.sum_range_succ, add_right_comm, geom2 n, pow_succ]
    ring

lemma wmax_nonneg {V : Type*} (W : WGraph V) (hpos : W.PosWeights) : 0 ≤ W.wmax := by
  unfold WGraph.wmax
  exact Real.iSup_nonneg (fun e => (hpos e e.2).le)

end LS16

theorem solution {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (ξ p pt : ℝ) (hξ : 1 ≤ ξ) (hp : 0 ≤ p) (hpt : pt ≤ ξ * p)
    (μ : PMF (Set W.G.edgeSet)) (hμ : W.HasEdgeRate μ pt)
    (A Λ Δ : ℝ) (hA : 0 < A) (hΛ : 0 ≤ Λ) (hΔ : 0 ≤ Δ) (hloc : W.LocalityReal A Λ Δ)
    (lam β γ c : ℝ) (hlam : 1 < lam) (hβ : 0 < β) (hγ : 0 < γ)
    (f : ℕ → ℝ) (hf0 : ∀ k, 1 ≤ k → 0 ≤ f k) (hfmono : ∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n)
    (hfc : ∀ k, 1 ≤ k → ∑ j ∈ Finset.range (k - 1), f (k - j) * 2 ^ j ≤ c * 2 ^ (k - 1))
    (dE bE : ℕ → ℝ) (hb : ∀ k, 1 ≤ k → bE k ≤ β * lam ^ f (k + 1) + W.wmax)
    (hd : ∀ k, 1 ≤ k → dE k ≤ γ * lam ^ f k - W.wmax) (hsc : ScaleSeq dE bE)
    (hsep : ∀ k, 1 ≤ k → 4 * bE k + 3 * dE k ≤ dE (k + 1)) :
    ∀ k, 1 ≤ k → ∀ e : W.G.edgeSet,
      μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k} ≤
        ENNReal.ofReal
          ((1 / (A * (lam ^ (-f 1) + Λ * (β + (γ + W.wmax * lam ^ (-f 1)) / 2)) ^ Δ)) *
            (p / pthS110 ξ A lam c Δ Λ β γ W.wmax (f 1)) ^ (2 ^ (k - 1))) := by
  intro k hk e
  have h15 := LS15_bound W hpos μ pt hμ A Λ Δ hloc dE bE hsc hsep k hk e
  have hwm := LS16.wmax_nonneg W hpos
  rcases lt_or_ge pt 0 with hneg | hnn
  · -- every edge has probability zero
    have h1 : μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k} ≤
        μ.toOuterMeasure {N : Set W.G.edgeSet | {e} ⊆ N} := by
      apply MeasureTheory.measure_mono
      intro N hN
      have h2 : e ∈ W.eIsol dE bE N k := proposition_S12 W hpos dE bE hsc N k hN
      exact Set.singleton_subset_iff.mpr (LS16.eIsol_subset W dE bE N k h2)
    have h3 := hμ {e}
    rw [Set.ncard_singleton, pow_one, ENNReal.ofReal_of_nonpos hneg.le] at h3
    exact (h1.trans h3).trans bot_le
  refine h15.trans (ENNReal.ofReal_le_ofReal ?_)
  set Y : ℝ := lam ^ (-f 1) + Λ * (β + (γ + W.wmax * lam ^ (-f 1)) / 2) with hY
  have hlam0 : 0 < lam := by linarith
  have hY0 : 0 < Y := by
    have h1 : 0 < lam ^ (-f 1) := Real.rpow_pos_of_pos hlam0 _
    have h2 : 0 ≤ Λ * (β + (γ + W.wmax * lam ^ (-f 1)) / 2) := by
      apply mul_nonneg hΛ
      have : 0 ≤ W.wmax * lam ^ (-f 1) := mul_nonneg hwm h1.le
      linarith
    linarith
  set X : ℝ := A * Y ^ Δ with hX
  have hX0 : 0 < X := mul_pos hA (Real.rpow_pos_of_pos hY0 _)
  set Nn : ℕ := 2 ^ (k - 1) with hNn
  set S : ℕ := ∑ j ∈ Finset.range (k - 1), 2 ^ j with hS
  have hSN : S + 1 = Nn := LS16.geom2 (k - 1)
  -- factor bound
  have hfac : ∀ j ∈ Finset.range (k - 1),
      A * (1 + Λ * (bE (k - j - 1) + dE (k - j - 1) / 2)) ^ Δ ≤ lam ^ (Δ * f (k - j)) * X := by
    intro j hj
    have hjk : j < k - 1 := Finset.mem_range.mp hj
    set m := k - j - 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hmk : m + 1 = k - j := by omega
    have hF1 : f 1 ≤ f (k - j) := hfmono 1 (k - j) le_rfl (by omega)
    have hFm : f m ≤ f (k - j) := hfmono m (k - j) hm1 (by omega)
    have hL1 : 1 ≤ lam ^ (f (k - j) - f 1) := Real.one_le_rpow hlam.le (by linarith)
    have hLm : lam ^ f m ≤ lam ^ f (k - j) := Real.rpow_le_rpow_of_exponent_le hlam.le hFm
    have hsplit : lam ^ f (k - j) * lam ^ (-f 1) = lam ^ (f (k - j) - f 1) := by
      rw [← Real.rpow_add hlam0]; ring_nf
    have hbm := hb m hm1
    rw [hmk] at hbm
    have hdm := hd m hm1
    have hscm := hsc.2 m hm1
    have hbase0 : 0 ≤ 1 + Λ * (bE m + dE m / 2) := by
      have : 0 ≤ bE m + dE m / 2 := by linarith
      have := mul_nonneg hΛ this
      linarith
    have hbase : 1 + Λ * (bE m + dE m / 2) ≤ lam ^ f (k - j) * Y := by
      have h2 : bE m + dE m / 2 ≤
          β * lam ^ f (k - j) + (γ * lam ^ f (k - j) + W.wmax * lam ^ (f (k - j) - f 1)) / 2 := by
        have h3 : W.wmax ≤ W.wmax * lam ^ (f (k - j) - f 1) := le_mul_of_one_le_right hwm hL1
        have h4 : γ * lam ^ f m ≤ γ * lam ^ f (k - j) := mul_le_mul_of_nonneg_left hLm hγ.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left h2 hΛ
      calc 1 + Λ * (bE m + dE m / 2) ≤ lam ^ (f (k - j) - f 1) +
            Λ * (β * lam ^ f (k - j) + (γ * lam ^ f (k - j) + W.wmax * lam ^ (f (k - j) - f 1)) / 2) := by
            linarith
        _ = lam ^ f (k - j) * Y := by
            rw [hY, ← hsplit]
            ring
    calc A * (1 + Λ * (bE m + dE m / 2)) ^ Δ ≤ A * (lam ^ f (k - j) * Y) ^ Δ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase0 hbase hΔ) hA.le
      _ = lam ^ (Δ * f (k - j)) * X := by
          rw [Real.mul_rpow (Real.rpow_nonneg hlam0.le _) hY0.le, ← Real.rpow_mul hlam0.le, hX]
          ring_nf
  have hcp : clusterProd A Λ Δ dE bE k ≤ lam ^ (Δ * (c * 2 ^ (k - 1))) * X ^ S := by
    unfold clusterProd
    calc ∏ j ∈ Finset.range (k - 1), (A * (1 + Λ * (bE (k - j - 1) + dE (k - j - 1) / 2)) ^ Δ) ^ 2 ^ j
        ≤ ∏ j ∈ Finset.range (k - 1), (lam ^ (Δ * f (k - j)) * X) ^ 2 ^ j := by
          apply Finset.prod_le_prod
          · intro j _
            exact pow_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (by
              have hj1 : 1 ≤ k - j - 1 ∨ k - j - 1 = 0 := by omega
              rcases hj1 with hj1 | hj1
              · have := hsc.2 (k - j - 1) hj1
                have : 0 ≤ bE (k - j - 1) + dE (k - j - 1) / 2 := by linarith
                have := mul_nonneg hΛ this
                linarith
              · exfalso
                have := Finset.mem_range.mp ‹_›
                omega) _)) _
          · intro j hj
            exact pow_le_pow_left₀ (mul_nonneg hA.le (Real.rpow_nonneg (by
              have hjk : j < k - 1 := Finset.mem_range.mp hj
              have := hsc.2 (k - j - 1) (by omega)
              have : 0 ≤ bE (k - j - 1) + dE (k - j - 1) / 2 := by linarith
              have := mul_nonneg hΛ this
              linarith) _)) (hfac j hj) _
      _ = lam ^ (Δ * ∑ j ∈ Finset.range (k - 1), f (k - j) * 2 ^ j) * X ^ S := by
          rw [Finset.prod_congr rfl (fun j _ => mul_pow (lam ^ (Δ * f (k - j))) X (2 ^ j)),
            Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum,
            Real.rpow_sum_of_pos hlam0]
          congr 1
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
          push_cast
          ring_nf
      _ ≤ lam ^ (Δ * (c * 2 ^ (k - 1))) * X ^ S := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hX0.le _)
          exact Real.rpow_le_rpow_of_exponent_le hlam.le (mul_le_mul_of_nonneg_left (hfc k hk) hΔ)
  have hcp0 : 0 ≤ clusterProd A Λ Δ dE bE k := by
    unfold clusterProd
    apply Finset.prod_nonneg
    intro j hj
    have hjk : j < k - 1 := Finset.mem_range.mp hj
    have := hsc.2 (k - j - 1) (by omega)
    have h1 : 0 ≤ bE (k - j - 1) + dE (k - j - 1) / 2 := by linarith
    have h2 := mul_nonneg hΛ h1
    exact pow_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (by linarith) _)) _
  have hpth : p / pthS110 ξ A lam c Δ Λ β γ W.wmax (f 1) = ξ * p * lam ^ (c * Δ) * X := by
    unfold pthS110
    rw [div_div_eq_mul_div, div_one, hX, ← hY]
    ring
  rw [hpth]
  have hptN : pt ^ Nn ≤ (ξ * p) ^ Nn := pow_le_pow_left₀ hnn hpt _
  calc pt ^ Nn * clusterProd A Λ Δ dE bE k
      ≤ (ξ * p) ^ Nn * (lam ^ (Δ * (c * 2 ^ (k - 1))) * X ^ S) :=
        mul_le_mul hptN hcp hcp0 (pow_nonneg (mul_nonneg (by linarith) hp) _)
    _ = 1 / X * (ξ * p * lam ^ (c * Δ) * X) ^ Nn := by
        have hlamN : lam ^ (Δ * (c * 2 ^ (k - 1))) = (lam ^ (c * Δ)) ^ (S + 1) := by
          rw [← Real.rpow_natCast (lam ^ (c * Δ)) (S + 1), ← Real.rpow_mul hlam0.le, hSN, hNn]
          push_cast
          ring_nf
        have key : ∀ (a L Z : ℝ) (n : ℕ), Z ≠ 0 →
            a ^ (n + 1) * (L ^ (n + 1) * Z ^ n) = 1 / Z * (a * L * Z) ^ (n + 1) := by
          intro a L Z n hZ
          rw [mul_pow, mul_pow, pow_succ Z n]
          field_simp
        rw [hlamN, ← hSN]
        exact key (ξ * p) (lam ^ (c * Δ)) X S hX0.ne'
