-- Prove2me | solution 1 for CompetitiveChores.RichFamily.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T15:05:51.969947+00:00
-- url     : https://prove2.me/submissions/39f09ffe-f3ba-4b79-a6c6-ebb569d885b1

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

private theorem cover {v : Fin n → Fin m → ℝ} (hv : ∀ i j, v i j < 0) {τ : Fin n → ℝ} {i : Fin n} {j : Fin m}
    (h : (i,j) ∈ mwwGraph v τ) : ∃ z, IsFeasible z ∧ utilityProfile v z ∈ paretoFace v τ ∧ (i,j) ∈ consumptionGraph z := by
  let : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨p,hp⟩ := maxPick v τ
  let r (x : Fin m) := if x = j then i else p x
  refine ⟨pureAlloc r,feasible _,(criterion _ hv _ _ (feasible _)).2 ?_,?_⟩
  · intro ⟨a,b⟩ he; have hpos : 0 < pureAlloc r a b := (mem_filter.mp he).2
    have eq : r b = a := by by_contra hn; simp [pureAlloc,hn] at hpos
    subst a; by_cases hb : b = j
    · subst b; simpa [r] using h
    · simpa [r,hb] using (edge hv τ (p b) b).2 (hp b)
  · apply mem_filter.mpr; exact ⟨mem_univ _,by change 0 < pureAlloc r i j; simp [pureAlloc,r]⟩
end ChoreFace

open ChoreFace in
theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) :
    (∀ τ τ' : Fin n → ℝ, (∀ i, 0 < τ i) → (∀ i, 0 < τ' i) →
      (paretoFace v τ = paretoFace v τ' ↔ mwwGraph v τ = mwwGraph v τ')) ∧
    ∀ τ : Fin n → ℝ, (∀ i, 0 < τ i) → ∀ z, IsFeasible z →
      (utilityProfile v z ∈ paretoFace v τ ↔ consumptionGraph z ⊆ mwwGraph v τ) := by
  refine ⟨?_,fun τ _ z hz => criterion _ hv _ _ hz⟩
  intro τ τ' _ _
  have incl {x y : Fin n → ℝ} (h : paretoFace v x ⊆ paretoFace v y) : mwwGraph v x ⊆ mwwGraph v y := by
    intro ⟨i,j⟩ he; obtain ⟨z,hz,hu,hm⟩ := cover hv he; exact (criterion _ hv _ _ hz).1 (h hu) hm
  refine ⟨fun h => Subset.antisymm (incl h.le) (incl h.ge),?_⟩
  intro hg; ext u; constructor <;> intro hu
  · obtain ⟨z,hz,rfl⟩ := hu.1; exact (criterion _ hv _ _ hz).2 (hg ▸ (criterion _ hv _ _ hz).1 hu)
  · obtain ⟨z,hz,rfl⟩ := hu.1; exact (criterion _ hv _ _ hz).2 (hg.symm ▸ (criterion _ hv _ _ hz).1 hu)
