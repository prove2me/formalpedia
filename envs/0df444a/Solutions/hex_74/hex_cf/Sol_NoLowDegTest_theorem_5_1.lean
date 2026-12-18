-- Prove2me | solution 1 for NoLowDegTest.theorem_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:52:42.514616+00:00
-- url     : https://prove2.me/submissions/f6a7496a-d38b-425a-aab1-ece72a0a740a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount
import Theorems.hex_4d.hex_8c.Thm_NoLowDegTest_theorem_5_4
import Theorems.hex_17.hex_47.Thm_NoLowDegTest_corollary_5_13

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace C514

/-- The coordinate map of a functional on `P_{m,d,q}` in the monomial spanning family. -/
noncomputable def coordMap (m q : ℕ) (d : ℤ) :
    Module.Dual (ZMod q) (polySpace m q d) →ₗ[ZMod q] (Monos m q d → ZMod q) where
  toFun φ := fun α => φ ⟨monomial α.1, Submodule.subset_span ⟨α, rfl⟩⟩
  map_add' φ ψ := by funext α; simp
  map_smul' c φ := by funext α; simp

lemma coordMap_evalE (m q : ℕ) (d : ℤ) (u : Fin m → ZMod q) :
    coordMap m q d (evalE m q d u) = column m q d u := by
  funext α; rfl

lemma coordMap_ker (m q : ℕ) (d : ℤ) : LinearMap.ker (coordMap m q d) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro φ hφ
  ext ⟨f, hf⟩
  simp only [LinearMap.zero_apply]
  have hspan : ∀ g (hg : g ∈ polySpace m q d), φ ⟨g, hg⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      exact congrFun hφ α
    | zero => exact (map_zero φ : φ 0 = 0) ▸ rfl
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : polySpace m q d) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | smul c x hx ih =>
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : polySpace m q d) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul, ih, smul_zero]
  exact hspan f hf



lemma pat_apply_out {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (c : Fin t → (ZMod q)ˣ)
    (a : Fin t → (Fin m → ZMod q)) (x : Fin m → ZMod q) (hx : x ∉ Finset.univ.image a) :
    (∑ i, Pi.single (a i) ((c i : (ZMod q)ˣ) : ZMod q) : (Fin m → ZMod q) → ZMod q) x = 0 := by
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Pi.single_apply, if_neg]
  intro h; apply hx; rw [h]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)

lemma pat_apply_in {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (c : Fin t → (ZMod q)ˣ)
    (a : Fin t → (Fin m → ZMod q)) (ha : Function.Injective a) (j : Fin t) :
    (∑ i, Pi.single (a i) ((c i : (ZMod q)ˣ) : ZMod q) : (Fin m → ZMod q) → ZMod q) (a j) =
      ((c j : (ZMod q)ˣ) : ZMod q) := by
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  have : ∀ i, (a j = a i) ↔ (j = i) := fun i => ⟨fun h => ha h, fun h => h ▸ rfl⟩
  simp only [this]
  rw [Finset.sum_ite_eq]; simp

lemma wt_pat {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (c : Fin t → (ZMod q)ˣ)
    (a : Fin t → (Fin m → ZMod q)) (ha : Function.Injective a) :
    wt (∑ i, Pi.single (a i) ((c i : (ZMod q)ˣ) : ZMod q) : (Fin m → ZMod q) → ZMod q) = t := by
  unfold wt
  have : (Finset.univ.filter fun x =>
      (∑ i, Pi.single (a i) ((c i : (ZMod q)ˣ) : ZMod q) : (Fin m → ZMod q) → ZMod q) x ≠ 0) =
      Finset.univ.image a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; by_contra hn; exact hx (pat_apply_out c a x hn)
    · intro hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [pat_apply_in c a ha j]
      exact (c j).ne_zero
  rw [this, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]

lemma good_sub {m q : ℕ} [hq : Fact q.Prime] (d t : ℕ) (c : Fin t → (ZMod q)ˣ)
    (a : Fin t → (Fin m → ZMod q))
    (h : LinearIndependent (ZMod q) (fun i => evalE m q d (a i))) :
    ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
      e' - ∑ i, Pi.single (a i) ((c i : (ZMod q)ˣ) : ZMod q) ∈
        RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) →
      e' = ∑ i, Pi.single (a i) ((c i : (ZMod q)ˣ) : ZMod q) := by
  have hinj : Function.Injective a := fun i j hij => h.injective (by simp only [hij])
  set U := Finset.univ.image a with hUdef
  have hU : LinearIndependent (ZMod q) (fun u : U => column m q d (u : Fin m → ZMod q)) := by
    have h2 : LinearIndependent (ZMod q) (fun i => column m q d (a i)) := by
      have := h.map' (coordMap m q d) (coordMap_ker m q d)
      simpa [Function.comp_def, coordMap_evalE] using this
    let e : Fin t ≃ U := Equiv.ofBijective
      (fun i => ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
      ⟨fun i j hij => hinj (congrArg Subtype.val hij), fun ⟨u, hu⟩ => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu; exact ⟨i, rfl⟩⟩
    exact (linearIndependent_equiv e).1 h2
  intro e' hwt hmem
  by_contra hne
  have := corollary_5_13 d U hU _ (fun x hx => pat_apply_out c a x hx) e' hmem hne
  rw [wt_pat c a hinj] at this
  omega

end C514

open Classical in
/-- Theorem 5.1, arXiv:2608.00265v1, p. 25 (generalization of [ASW15, Theorem 6.2]): let `q` be
prime, `m ≥ 1`, `0 ≤ d ≤ ⌊(m(q−1)−2)/2⌋`, `0 ≤ r ≤ m`, `t ≤ D_{d,q}(r)` a positive integer, and
`e_t = ∑_{i=1}^t c_i δ_{a_i}` for uniformly random `c_i ∈ F_q^×` and `a_i ∈ F_q^m`. Then
`RM_q[m, m(q−1) − (2d+2)]` can correct `e_t` (it is the only word of weight `≤ t` in its coset) with
probability at least `1 − tq^{r−m}`. -/
theorem solution {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ)
    (hd : 2 * d + 2 ≤ m * (q - 1)) (hr : r ≤ m) (ht1 : 1 ≤ t)
    (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤
      ((Finset.univ.filter fun ca : (Fin t → (ZMod q)ˣ) × (Fin t → (Fin m → ZMod q)) =>
          ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
            e' - ∑ i, Pi.single (ca.2 i) ((ca.1 i : (ZMod q)ˣ) : ZMod q) ∈
              RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) →
            e' = ∑ i, Pi.single (ca.2 i) ((ca.1 i : (ZMod q)ˣ) : ZMod q)).card : ℝ) /
        (((q : ℝ) - 1) ^ t * (q : ℝ) ^ (m * t)) := by
  have h54 := theorem_5_4 hm d r t (by omega) hr ht
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hcu : ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : q.Prime).one_lt.le, Nat.cast_one]
  refine le_trans h54 ?_
  set G := Finset.univ.filter fun v : Fin t → (Fin m → ZMod q) =>
    LinearIndependent (ZMod q) (fun i => evalE m q d (v i))
  set H := Finset.univ.filter (fun ca : (Fin t → (ZMod q)ˣ) × (Fin t → (Fin m → ZMod q)) =>
          ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
            e' - ∑ i, Pi.single (ca.2 i) ((ca.1 i : (ZMod q)ˣ) : ZMod q) ∈
              RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) →
            e' = ∑ i, Pi.single (ca.2 i) ((ca.1 i : (ZMod q)ˣ) : ZMod q)) with hH
  have hsub : (Finset.univ : Finset (Fin t → (ZMod q)ˣ)) ×ˢ G ⊆ H := by
    intro ca hca
    simp only [Finset.mem_product, Finset.mem_univ, true_and, G, H, Finset.mem_filter] at hca ⊢
    exact C514.good_sub d t ca.1 ca.2 hca
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  have hcard' : ((Fintype.card (ZMod q)ˣ : ℝ)) ^ t * (G.card : ℝ) ≤ (H.card : ℝ) := by
    exact_mod_cast hcard
  rw [hcu] at hcard'
  have hpos : (0 : ℝ) < ((q : ℝ) - 1) ^ t := by apply pow_pos; linarith
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (m * t) := by positivity
  rw [div_le_div_iff₀ hqpos (by positivity)]
  nlinarith [hcard', hpos, hqpos]
