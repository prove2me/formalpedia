-- Prove2me | solution 1 for CompetitiveChores.RichFamily.lemma_38
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T15:09:03.526006+00:00
-- url     : https://prove2.me/submissions/80b2b93d-8042-460c-88d5-061578b6f57e

import Definitions.hex_4d.hex_83.Def_CompetitiveChores_RichFamily_Graphs

open CompetitiveChores.RichFamily Finset
namespace ChoreFace
variable {n m : ℕ}
private def pureAlloc (p : Fin m → Fin n) (i : Fin n) (j : Fin m) : ℝ := if p j = i then 1 else 0
private theorem feasible (p : Fin m → Fin n) : IsFeasible (pureAlloc p) := by
  constructor
  · intro i j; unfold pureAlloc; split_ifs <;> norm_num
  · intro j; simp [pureAlloc]
private theorem welfare (v z : Fin n → Fin m → ℝ) (τ : Fin n → ℝ) :
    ∑ i, τ i * utilityProfile v z i = ∑ j, ∑ i, τ i * v i j * z i j := by
  simp only [utilityProfile,bundleUtility,mul_sum,mul_assoc]; exact sum_comm
private theorem edge {v : Fin n → Fin m → ℝ} (hv : ∀ i j, v i j < 0) (τ : Fin n → ℝ) (i : Fin n) (j : Fin m) :
    (i,j) ∈ mwwGraph v τ ↔ ∀ k, τ k * v k j ≤ τ i * v i j := by
  simp [mwwGraph, abs_of_neg (hv _ _), mul_neg, neg_le_neg_iff]
private theorem maxPick [Nonempty (Fin n)] (v : Fin n → Fin m → ℝ) (τ : Fin n → ℝ) :
    ∃ p : Fin m → Fin n, ∀ j i, τ i * v i j ≤ τ (p j) * v (p j) j := by
  classical
  have h (j : Fin m) := exists_max_image (univ : Finset (Fin n)) (fun i => τ i * v i j) univ_nonempty
  choose p _ hp using h
  exact ⟨p,fun j i => hp j i (mem_univ i)⟩

private theorem criterion (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (τ : Fin n → ℝ)
    (z : Fin n → Fin m → ℝ) (hz : IsFeasible z) :
    utilityProfile v z ∈ paretoFace v τ ↔ consumptionGraph z ⊆ mwwGraph v τ := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl hi => exact ⟨fun _ ⟨i,_⟩ => isEmptyElim i,fun _ => ⟨⟨z,hz,rfl⟩,by simp⟩⟩
  | inr hi =>
    obtain ⟨p,hp⟩ := maxPick v τ
    let best j := τ (p j) * v (p j) j
    let gap (y : Fin n → Fin m → ℝ) i j := (best j - τ i * v i j) * y i j
    have nn (y) (hy : IsFeasible y) (i j) : 0 ≤ gap y i j := mul_nonneg (sub_nonneg.mpr (hp j i)) (hy.1 i j)
    have loss (y) (hy : IsFeasible y) : ∑ j, ∑ i, gap y i j = (∑ j, best j) - ∑ i, τ i * utilityProfile v y i := by
      rw [welfare, ← sum_sub_distrib]; apply sum_congr rfl; intro j _
      simp [gap,sub_mul,sum_sub_distrib,← mul_sum, hy.2 j]
    have pure : ∑ i, τ i * utilityProfile v (pureAlloc p) i = ∑ j, best j := by
      rw [welfare]; simp [pureAlloc,mul_ite,best]
    constructor
    · intro h e he; obtain ⟨i,j⟩ := e
      have opt := h.2 _ (show utilityProfile v (pureAlloc p) ∈ feasibleUtilities v from ⟨_,feasible p,rfl⟩)
      rw [pure] at opt
      have hz0 : ∑ j, ∑ i, gap z i j ≤ 0 := by rw [loss z hz]; linarith
      have hle := calc gap z i j ≤ ∑ i, gap z i j := single_le_sum (fun x _ => nn z hz x j) (mem_univ i)
                       _ ≤ ∑ y, ∑ x, gap z x y := single_le_sum (fun y _ => sum_nonneg fun x _ => nn z hz x y) (mem_univ j)
      have heq := le_antisymm (hle.trans hz0) (nn z hz i j)
      have hpos : 0 < z i j := (mem_filter.mp he).2
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpos.ne')
      exact (edge hv τ i j).2 fun x => (hp j x).trans_eq eq
    · intro inc; refine ⟨⟨z,hz,rfl⟩,?_⟩; rintro _ ⟨y,hy,rfl⟩
      have gz (i j) : gap z i j = 0 := by
        by_cases h : 0 < z i j
        · have win := (edge hv τ i j).1 (inc (mem_filter.mpr ⟨mem_univ _,h⟩)) (p j)
          simp [gap, show best j = τ i * v i j from le_antisymm win (hp j i)]
        · simp [gap,le_antisymm (le_of_not_gt h) (hz.1 i j)]
      have hl := loss z hz; simp [gz] at hl
      have hy' := loss y hy
      have nonneg : 0 ≤ ∑ j, ∑ i, gap y i j := sum_nonneg fun j _ => sum_nonneg fun i _ => nn y hy i j
      linarith

private theorem posEntry {v : Fin n → Fin m → ℝ} {b : Fin n → ℝ} {z : Fin n → Fin m → ℝ}
    {p : Fin m → ℝ} (hc : IsCompetitiveWith v b z p) (hb : ∀ i, b i < 0) (i : Fin n) : ∃ j, 0 < z i j := by
  by_contra! h
  have eq (j) := le_antisymm (h j) (hc.1.1 i j)
  have := (hc.2.2 i).1; simp [bundlePrice,eq] at this; linarith [hb i]

private theorem supportPrices (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (hc : IsCompetitive v b z) :
    (∀ i, utilityProfile v z i < 0) ∧ consumptionGraph z ⊆ mwwGraph v (fun i => b i / utilityProfile v z i) := by
  classical
  obtain ⟨p,hc⟩ := hc
  let u := utilityProfile v z
  have hu (i) : u i < 0 := by
    obtain ⟨j,hj⟩ := posEntry hc hb i
    exact sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hv i k).le (hc.1.1 i k)) ⟨j,mem_univ _,mul_neg_of_neg_of_pos (hv i j) hj⟩
  let τ i := b i / u i
  have upper (i j) : τ i * v i j ≤ p j := by
    let x (k : Fin m) := if j = k then b i / p j else 0
    have hn (k) : 0 ≤ x k := by dsimp [x]; split_ifs; exact (div_pos_of_neg_of_neg (hb i) (hc.2.1 j)).le; rfl
    have price : bundlePrice p x = b i := by simp [bundlePrice,x,mul_ite]; field_simp [(hc.2.1 j).ne]
    have opt := (hc.2.2 i).2 x hn price.le
    change bundleUtility v i x ≤ u i at opt
    simp [bundleUtility,x,mul_ite] at opt
    have h : v i j * b i / p j ≤ u i := by simpa [mul_div_assoc] using opt
    have hh := (div_le_iff_of_neg (hc.2.1 j)).mp h
    have hh' : b i * v i j / u i ≤ p j := (div_le_iff_of_neg (hu i)).mpr (by linarith)
    simpa [τ,div_mul_eq_mul_div] using hh'
  refine ⟨hu,?_⟩; intro ⟨i,j⟩ he
  have gap (k) : 0 ≤ (p k - τ i * v i k) * z i k := mul_nonneg (sub_nonneg.mpr (upper i k)) (hc.1.1 i k)
  have ident : ∑ k, (p k - τ i * v i k) * z i k = bundlePrice p (z i) - b i := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,bundlePrice]
    change _ - τ i * u i = _; rw [show τ i * u i = b i from div_mul_cancel₀ _ (hu i).ne]
  have zero := le_antisymm (((single_le_sum (fun k _ => gap k) (mem_univ j)).trans_eq ident).trans (sub_nonpos.mpr (hc.2.2 i).1)) (gap j)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (show 0 < z i j from (mem_filter.mp he).2).ne')
  exact (edge hv τ i j).2 fun k => (upper k j).trans_eq eq

private theorem competitive (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (hz : IsFeasible z) (hu : ∀ i, utilityProfile v z i < 0)
    (inc : consumptionGraph z ⊆ mwwGraph v (fun i => b i / utilityProfile v z i)) : IsCompetitive v b z := by
  classical
  let τ i := b i / utilityProfile v z i
  have ht (i) : 0 < τ i := div_pos_of_neg_of_neg (hb i) (hu i)
  have active (j : Fin m) : ∃ i, 0 < z i j := by
    by_contra! h
    have eq (i) := le_antisymm (h i) (hz.1 i j)
    simpa [eq] using hz.2 j
  choose r hr using active
  let p (j : Fin m) := τ (r j) * v (r j) j
  have win {i j} (h : 0 < z i j) := (edge hv τ i j).mp (inc (mem_filter.mpr ⟨mem_univ _, h⟩))
  have upper (i j) : τ i * v i j ≤ p j := win (hr j) i
  have eq (i j) (h : 0 < z i j) : p j = τ i * v i j := le_antisymm (win h _) (upper i j)
  have price (i) : bundlePrice p (z i) = b i := by
    calc _ = ∑ j, τ i * (v i j * z i j) := by
              apply sum_congr rfl; intro j _; by_cases h : 0 < z i j
              · rw [eq i j h, mul_assoc]
              · simp [le_antisymm (le_of_not_gt h) (hz.1 i j)]
         _ = τ i * utilityProfile v z i := (mul_sum ..).symm
         _ = _ := div_mul_cancel₀ _ (hu i).ne
  refine ⟨p,hz,fun j => mul_neg_of_pos_of_neg (ht _) (hv _ _),fun i => ⟨(price i).le,?_⟩⟩
  intro x hx hbudget
  apply le_of_mul_le_mul_left (a := τ i) _ (ht i)
  change τ i * bundleUtility v i x ≤ τ i * utilityProfile v z i
  rw [show τ i * utilityProfile v z i = b i from div_mul_cancel₀ _ (hu i).ne]
  apply le_trans _ hbudget; unfold bundleUtility bundlePrice; rw [mul_sum]; apply sum_le_sum
  intro j _; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (upper i j) (hx j)
end ChoreFace

open ChoreFace in
theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (hz : IsFeasible z) :
    List.TFAE
      [ IsCompetitive v b z,
        (∀ i, utilityProfile v z i < 0) ∧ ∀ i j, 0 < z i j → ∀ i',
            v i' j * b i' / utilityProfile v z i' ≤ v i j * b i / utilityProfile v z i,
        (∀ i, utilityProfile v z i < 0) ∧ ∀ y, IsFeasible y →
            ∑ i, b i / utilityProfile v z i * utilityProfile v y i ≤
              ∑ i, b i / utilityProfile v z i * utilityProfile v z i ] := by
  let τ i := b i / utilityProfile v z i
  have equiv : consumptionGraph z ⊆ mwwGraph v τ ↔ ∀ i j, 0 < z i j → ∀ k, v k j * b k / utilityProfile v z k ≤ v i j * b i / utilityProfile v z i := by
    constructor
    · intro h i j hij k
      simpa [τ,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using ((edge hv τ i j).mp (h (mem_filter.mpr ⟨mem_univ _,hij⟩)) k)
    · intro h ⟨i,j⟩ he; apply (edge hv τ i j).mpr; intro k
      simpa [τ,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h i j (mem_filter.mp he).2 k
  tfae_have 1 ↔ 2 := ⟨fun h => ⟨(supportPrices v hv b hb z h).1,equiv.mp (supportPrices v hv b hb z h).2⟩,fun h => competitive v hv b hb z hz h.1 (equiv.mpr h.2)⟩
  tfae_have 2 ↔ 3 := by
    constructor
    · intro ⟨hu,h⟩; have hf := (criterion v hv τ z hz).mpr (equiv.mpr h)
      exact ⟨hu,fun y hy => hf.2 _ ⟨y,hy,rfl⟩⟩
    · intro ⟨hu,h⟩; refine ⟨hu,equiv.mp ((criterion v hv τ z hz).mp ⟨⟨z,hz,rfl⟩,?_⟩)⟩; rintro _ ⟨y,hy,rfl⟩; exact h y hy
  tfae_finish
