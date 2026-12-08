-- Prove2me | solution 1 for PottsCIZeroFree.lemma_4_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:47:11.273637+00:00
-- url     : https://prove2.me/submissions/ae3b6640-c0cf-401f-9367-827e574436d7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Definitions.hex_1c.hex_a1.Def_PottsCIZeroFree_softKernel
import Theorems.hex_ca.hex_67.Thm_PottsCIZeroFree_proposition_4_10

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

open MarkovMixing

/-! ## Transportation-distance helpers (as in the proof of Lemma 4.2) -/

section l411_transport

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem l411_W_le_cost {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {μ ν : V → ℝ}
    {q : V × V → ℝ} (hq : IsCoupling μ ν q) :
    transportDist ρ μ ν ≤ ∑ p : V × V, ρ p.1 p.2 * q p := by
  unfold transportDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨q', hq', rfl⟩
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)
  · exact ⟨q, hq, rfl⟩

theorem l411_prod_coupling {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν) :
    IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
  refine ⟨⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hν.2, hμ.2]
  · intro x
    simp [← Finset.mul_sum, hν.2]
  · intro y
    simp [← Finset.sum_mul, hμ.2]

theorem l411_exists_coupling_lt (ρ : V → V → ℝ) {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      ∑ p : V × V, ρ p.1 p.2 * q p < transportDist ρ μ ν + ε := by
  have hne : ({e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      e = ∑ p : V × V, ρ p.1 p.2 * q p}).Nonempty :=
    ⟨_, _, l411_prod_coupling hμ hν, rfl⟩
  obtain ⟨e, ⟨q, hq, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨q, hq, he⟩

theorem l411_diag_coupling {μ : V → ℝ} (hμ : IsDist μ) :
    IsCoupling μ μ (fun p => if p.1 = p.2 then μ p.1 else 0) := by
  refine ⟨⟨fun p => by dsimp only; split_ifs <;> simp [hμ.1], ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa using hμ.2
  · intro x
    simp
  · intro y
    simp [eq_comm]

theorem l411_sum_diag (f : V × V → ℝ) (μ : V → ℝ) :
    ∑ p : V × V, f p * (if p.1 = p.2 then μ p.1 else 0) = ∑ x, f (x, x) * μ x := by
  rw [Fintype.sum_prod_type]
  simp

theorem l411_glue_left {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (x y : V) :
    ∑ z, q₁ (x, y) * q₂ (y, z) / lam y = q₁ (x, y) := by
  rw [← Finset.sum_div, ← Finset.mul_sum, h₂.2.1 y]
  by_cases hy : lam y = 0
  · have : q₁ (x, y) = 0 := by
      have hs := h₁.2.2 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₁.1.1 (i, y))).1 hs x
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem l411_glue_right {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (y z : V) :
    ∑ x, q₁ (x, y) * q₂ (y, z) / lam y = q₂ (y, z) := by
  rw [← Finset.sum_div, ← Finset.sum_mul, h₁.2.2 y]
  by_cases hy : lam y = 0
  · have : q₂ (y, z) = 0 := by
      have hs := h₂.2.1 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₂.1.1 (y, i))).1 hs z
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem l411_glue_coupling {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    IsCoupling μ ν (fun p => ∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have hm1 : ∀ x, ∑ z, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = μ x := by
    intro x
    rw [Finset.sum_comm]
    simp only [l411_glue_left h₁ h₂]
    exact h₁.2.1 x
  have hm2 : ∀ z, ∑ x, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = ν z := by
    intro z
    rw [Finset.sum_comm]
    simp only [l411_glue_right h₁ h₂]
    exact h₂.2.2 z
  refine ⟨⟨fun p => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y), ?_⟩, hm1, hm2⟩
  rw [Fintype.sum_prod_type]
  simp only [hm1]
  rw [← h₁.1.2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => (h₁.2.1 x).symm

theorem l411_three_sum_le {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    (r : V → V → V → ℝ) (hr0 : ∀ x y z, 0 ≤ r x y z) (a b : V → V → ℝ)
    (hL : ∀ x y, ∑ z, r x y z = a x y) (hR : ∀ y z, ∑ x, r x y z = b y z) :
    ∑ x, ∑ z, ρ x z * ∑ y, r x y z ≤
      ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
  calc ∑ x, ∑ z, ρ x z * ∑ y, r x y z
      = ∑ x, ∑ z, ∑ y, ρ x z * r x y z := by simp only [Finset.mul_sum]
    _ ≤ ∑ x, ∑ z, ∑ y, (ρ x y * r x y z + ρ y z * r x y z) := by
        gcongr with x _ z _ y _
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hρ x y z) (hr0 x y z)
    _ = ∑ x, ∑ z, ∑ y, ρ x y * r x y z + ∑ x, ∑ z, ∑ y, ρ y z * r x y z := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ x, ∑ y, ∑ z, ρ x y * r x y z + ∑ y, ∑ z, ∑ x, ρ y z * r x y z := by
        congr 1
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm]
          exact Finset.sum_comm
    _ = ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
        simp only [← Finset.mul_sum, hL, hR]

theorem l411_glue_cost {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    ∑ p : V × V, ρ p.1 p.2 * (∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) ≤
      ∑ p : V × V, ρ p.1 p.2 * q₁ p + ∑ p : V × V, ρ p.1 p.2 * q₂ p := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have := l411_three_sum_le hρ (fun x y z => q₁ (x, y) * q₂ (y, z) / lam y)
    (fun x y z => div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y))
    (fun x y => q₁ (x, y)) (fun y z => q₂ (y, z)) (l411_glue_left h₁ h₂)
    (l411_glue_right h₁ h₂)
  simpa only [Fintype.sum_prod_type] using this

/-- Triangle inequality for the transportation distance. -/
theorem l411_W_triangle {ρ : V → V → ℝ} (hρ0 : ∀ a b, 0 ≤ ρ a b)
    (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {μ lam ν : V → ℝ} (hμ : IsDist μ)
    (hlam : IsDist lam) (hν : IsDist ν) :
    transportDist ρ μ ν ≤ transportDist ρ μ lam + transportDist ρ lam ν := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨q₁, h₁, c₁⟩ := l411_exists_coupling_lt ρ hμ hlam (half_pos hε)
  obtain ⟨q₂, h₂, c₂⟩ := l411_exists_coupling_lt ρ hlam hν (half_pos hε)
  calc transportDist ρ μ ν ≤ _ := l411_W_le_cost hρ0 (l411_glue_coupling h₁ h₂)
    _ ≤ _ := l411_glue_cost hρ h₁ h₂
    _ < _ := by linarith

end l411_transport

/-! ## Binomial fibre sums of independent coins -/

section l411_coins

variable {α : Type*} [DecidableEq α]

/-- Summing the coin weights `t^{|S|} x^{|T|-|S|}` over the coin sets `S ⊆ T` whose trace on
`U` is `B` gives `t^{|B|} x^{|U|-|B|}` (the coins outside `U` are summed out). -/
theorem l411_fiber (t x : ℝ) (htx : t + x = 1) (T U B : Finset α) (hUT : U ⊆ T) (hBU : B ⊆ U) :
    ∑ S ∈ T.powerset.filter (fun S => S ∩ U = B), t ^ S.card * x ^ (T.card - S.card) =
      t ^ B.card * x ^ (U.card - B.card) := by
  have key : ∑ S ∈ T.powerset.filter (fun S => S ∩ U = B), t ^ S.card * x ^ (T.card - S.card) =
      ∑ R ∈ (T \ U).powerset,
        t ^ B.card * x ^ (U.card - B.card) * (t ^ R.card * x ^ ((T \ U).card - R.card)) := by
    apply Finset.sum_nbij' (fun S => S \ U) (fun R => B ∪ R)
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hS.1 (le_refl U)
    · intro R hR
      rw [Finset.mem_powerset] at hR
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset (hBU.trans hUT) (hR.trans Finset.sdiff_subset), ?_⟩
      ext y
      constructor
      · intro hy
        rw [Finset.mem_inter, Finset.mem_union] at hy
        rcases hy.1 with h | h
        · exact h
        · exact absurd hy.2 (Finset.mem_sdiff.mp (hR h)).2
      · intro hy
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hy, hBU hy⟩
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [← hS.2]
      ext y
      by_cases hy : y ∈ U <;> simp [hy]
    · intro R hR
      rw [Finset.mem_powerset] at hR
      ext y
      constructor
      · intro hy
        rw [Finset.mem_sdiff, Finset.mem_union] at hy
        rcases hy.1 with h | h
        · exact absurd (hBU h) hy.2
        · exact h
      · intro hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy, (Finset.mem_sdiff.mp (hR hy)).2⟩
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have h1 : S.card = B.card + (S \ U).card := by
        rw [← hS.2]
        have := Finset.card_inter_add_card_sdiff S U
        omega
      have h2 : (S \ U).card ≤ (T \ U).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff hS.1 (le_refl U))
      have h3 : (T \ U).card + U.card = T.card := Finset.card_sdiff_add_card_eq_card hUT
      have h4 : B.card ≤ U.card := Finset.card_le_card hBU
      have h5 : T.card - S.card = (U.card - B.card) + ((T \ U).card - (S \ U).card) := by
        omega
      rw [h5, h1, pow_add, pow_add]
      ring
  rw [key, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, htx, one_pow, mul_one]

theorem l411_fiber' (t x : ℝ) (htx : t + x = 1) (T U B : Finset α) (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset.filter (fun S => S ∩ U = B), t ^ S.card * x ^ (T.card - S.card) =
      if B ⊆ U then t ^ B.card * x ^ (U.card - B.card) else 0 := by
  split_ifs with hBU
  · exact l411_fiber t x htx T U B hUT hBU
  · apply Finset.sum_eq_zero
    intro S hS
    rw [Finset.mem_filter] at hS
    exact absurd (by rw [← hS.2]; exact Finset.inter_subset_right) hBU

theorem l411_total (t x : ℝ) (htx : t + x = 1) (T : Finset α) :
    ∑ S ∈ T.powerset, t ^ S.card * x ^ (T.card - S.card) = 1 := by
  rw [Finset.sum_pow_mul_eq_add_pow, htx, one_pow]

/-- A single coin is one with probability `t`. -/
theorem l411_single (t x : ℝ) (htx : t + x = 1) (T : Finset α) (e : α) (he : e ∈ T) :
    ∑ S ∈ T.powerset.filter (fun S => e ∈ S), t ^ S.card * x ^ (T.card - S.card) = t := by
  have hf : T.powerset.filter (fun S => e ∈ S) =
      T.powerset.filter (fun S => S ∩ {e} = {e}) := by
    apply Finset.filter_congr
    intro S _
    constructor
    · intro h
      exact Finset.inter_singleton_of_mem h
    · intro h
      have : e ∈ S ∩ {e} := by rw [h]; exact Finset.mem_singleton_self e
      exact (Finset.mem_inter.mp this).1
  rw [hf, l411_fiber t x htx T {e} {e} (Finset.singleton_subset_iff.mpr he) le_rfl]
  simp

end l411_coins

/-! ## The common-coin activation of a pinned system -/

section l411_soft

variable {W : Type*} [Fintype W] {q : ℕ} {ι : Type*} [Fintype ι]

/-- The probability of the coin outcome `S` (coins that are one), for coins indexed by the free
edges of `E` and by the labels `ι`: each coin is one with probability `1 - x`. -/
noncomputable def l411P (E : SimpleGraph W) (x : ℝ) (S : Finset (Sym2 W) × Finset ι) : ℝ :=
  ((1 - x) ^ S.1.card * x ^ (E.edgeFinset.card - S.1.card)) *
    ((1 - x) ^ S.2.card * x ^ ((Finset.univ : Finset ι).card - S.2.card))

/-- The coin outcomes. -/
noncomputable def l411coin (E : SimpleGraph W) (ι : Type*) [Fintype ι] :
    Finset (Finset (Sym2 W) × Finset ι) :=
  E.edgeFinset.powerset ×ˢ (Finset.univ : Finset ι).powerset

/-- The active set on the side of `X`: the coins that are one and whose constraint `X`
satisfies. -/
noncomputable def l411AX (E : SimpleGraph W) (lab : ι → W × Fin q) (X : W → Fin q)
    (S : Finset (Sym2 W) × Finset ι) : Finset (Sym2 W) × Finset ι :=
  (S.1 ∩ satEdges E X, S.2 ∩ satLabels lab X)

theorem l411P_nonneg (E : SimpleGraph W) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (S : Finset (Sym2 W) × Finset ι) : 0 ≤ l411P E x S := by
  have ht : 0 ≤ 1 - x := by linarith
  unfold l411P
  exact mul_nonneg (mul_nonneg (pow_nonneg ht _) (pow_nonneg hx0 _))
    (mul_nonneg (pow_nonneg ht _) (pow_nonneg hx0 _))

/-- The marginal law of the `X`-side active set is the activation law `actProb X`. -/
theorem l411_fiber_actProb (E : SimpleGraph W) (lab : ι → W × Fin q) (x : ℝ) (X : W → Fin q)
    (A : Finset (Sym2 W) × Finset ι) :
    ∑ S ∈ (l411coin E ι).filter (fun S => l411AX E lab X S = A), l411P E x S =
      actProb E lab x X A := by
  have hfilter : (l411coin E ι).filter (fun S => l411AX E lab X S = A) =
      (E.edgeFinset.powerset.filter (fun S1 => S1 ∩ satEdges E X = A.1)) ×ˢ
        ((Finset.univ : Finset ι).powerset.filter (fun S2 => S2 ∩ satLabels lab X = A.2)) := by
    ext ⟨S1, S2⟩
    simp only [l411coin, l411AX, Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
    tauto
  rw [hfilter, Finset.sum_product]
  simp only [l411P]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rw [l411_fiber' (1 - x) x (by ring) E.edgeFinset (satEdges E X) A.1 (Finset.filter_subset _ _),
    l411_fiber' (1 - x) x (by ring) Finset.univ (satLabels lab X) A.2 (Finset.subset_univ _)]
  unfold actProb
  by_cases h1 : A.1 ⊆ satEdges E X <;> by_cases h2 : A.2 ⊆ satLabels lab X <;>
    simp only [h1, h2, if_true, if_false, and_true, and_false, mul_zero, zero_mul]
  rw [pow_add, pow_add]
  ring

/-- Averaging a function of the `X`-side active set over the coins is averaging it over the
activation law. -/
theorem l411_mix (E : SimpleGraph W) (lab : ι → W × Fin q) (x : ℝ) (X : W → Fin q)
    (g : Finset (Sym2 W) × Finset ι → ℝ) :
    ∑ S ∈ l411coin E ι, l411P E x S * g (l411AX E lab X S) =
      ∑ A, actProb E lab x X A * g A := by
  rw [← Finset.sum_fiberwise (l411coin E ι) (l411AX E lab X)]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [← l411_fiber_actProb E lab x X A, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [(Finset.mem_filter.mp hS).2]

theorem l411_coin_total (E : SimpleGraph W) (x : ℝ) :
    ∑ S ∈ l411coin E ι, l411P E x S = 1 := by
  unfold l411coin
  rw [Finset.sum_product]
  simp only [l411P]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, l411_total (1 - x) x (by ring), l411_total (1 - x) x (by ring), one_mul]

theorem l411_coin_edge (E : SimpleGraph W) (x : ℝ) (e : Sym2 W) (he : e ∈ E.edgeFinset) :
    ∑ S ∈ l411coin E ι, l411P E x S * (if e ∈ S.1 then (1 : ℝ) else 0) = 1 - x := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (l411coin E ι).filter (fun S => e ∈ S.1) =
      (E.edgeFinset.powerset.filter (fun S1 => e ∈ S1)) ×ˢ (Finset.univ : Finset ι).powerset := by
    ext ⟨S1, S2⟩
    simp only [l411coin, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hf, Finset.sum_product]
  simp only [l411P]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, l411_single (1 - x) x (by ring) _ e he, l411_total (1 - x) x (by ring),
    mul_one]

theorem l411_coin_label (E : SimpleGraph W) (x : ℝ) (i : ι) :
    ∑ S ∈ l411coin E ι, l411P E x S * (if i ∈ S.2 then (1 : ℝ) else 0) = 1 - x := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (l411coin E ι).filter (fun S => i ∈ S.2) =
      E.edgeFinset.powerset ×ˢ ((Finset.univ : Finset ι).powerset.filter (fun S2 => i ∈ S2)) := by
    ext ⟨S1, S2⟩
    simp only [l411coin, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hf, Finset.sum_product]
  simp only [l411P]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, l411_single (1 - x) x (by ring) _ i (Finset.mem_univ i),
    l411_total (1 - x) x (by ring), one_mul]

/-! ### The hard kernel and the soft kernel are Markov kernels -/

theorem l411_vp_bounds (s : ℕ) : 0 ≤ vigodaProfile s ∧ vigodaProfile s ≤ 1 := by
  unfold vigodaProfile
  split <;> norm_num

theorem l411_accept_bounds (E : SimpleGraph W) (L : W → Set (Fin q)) (X : W → Fin q) (u : W)
    (c : Fin q) :
    0 ≤ acceptProb vigodaProfile E L X u c ∧ acceptProb vigodaProfile E L X u c ≤ 1 := by
  unfold acceptProb
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨h0, h1⟩ := l411_vp_bounds (kempeComp E X u c).ncard
    refine ⟨div_nonneg h0 (Nat.cast_nonneg _), ?_⟩
    rcases Nat.eq_zero_or_pos (kempeComp E X u c).ncard with h | h
    · rw [h]; simp
    · exact div_le_one_of_le₀ (h1.trans (Nat.one_le_cast.mpr h)) (Nat.cast_nonneg _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem l411_flip_nonneg (E : SimpleGraph W) (L : W → Set (Fin q)) (X Y : W → Fin q) :
    0 ≤ flipKernel vigodaProfile E L X Y := by
  unfold flipKernel
  by_cases h : Fintype.card W = 0
  · rw [if_pos h]; split_ifs <;> norm_num
  · rw [if_neg h]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro u _
    apply Finset.sum_nonneg; intro c _
    obtain ⟨h0, h1⟩ := l411_accept_bounds E L X u c
    apply add_nonneg
    · apply mul_nonneg h0; split_ifs <;> norm_num
    · apply mul_nonneg (by linarith); split_ifs <;> norm_num

theorem l411_flip_sum (hq : 0 < q) (E : SimpleGraph W) (L : W → Set (Fin q)) (X : W → Fin q) :
    ∑ Y, flipKernel vigodaProfile E L X Y = 1 := by
  unfold flipKernel
  by_cases h : Fintype.card W = 0
  · simp only [if_pos h]
    simp
  · simp only [if_neg h]
    rw [← Finset.mul_sum]
    have hin : ∀ u c, ∑ Y, (acceptProb vigodaProfile E L X u c *
        (if Y = kempeSwap E X u c then (1 : ℝ) else 0) +
        (1 - acceptProb vigodaProfile E L X u c) * (if Y = X then (1 : ℝ) else 0)) = 1 := by
      intro u c
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_comm)]
    simp only [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hW : (0 : ℝ) < Fintype.card W := by
      exact_mod_cast Nat.pos_of_ne_zero h
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    field_simp

theorem l411_actProb_nonneg (E : SimpleGraph W) (lab : ι → W × Fin q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (X : W → Fin q) (A : Finset (Sym2 W) × Finset ι) :
    0 ≤ actProb E lab x X A := by
  unfold actProb
  split_ifs
  · exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hx0 _)
  · exact le_rfl

theorem l411_actProb_sum (E : SimpleGraph W) (lab : ι → W × Fin q) (x : ℝ) (X : W → Fin q) :
    ∑ A, actProb E lab x X A = 1 := by
  have := l411_mix E lab x X (fun _ => 1)
  simp only [mul_one] at this
  rw [← this, l411_coin_total]

theorem l411_soft_dist (hq : 0 < q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (E : SimpleGraph W)
    (lab : ι → W × Fin q) (X : W → Fin q) [inst : DecidableEq W] :
    IsDist (softKernel vigodaProfile x E lab X) := by
  obtain rfl : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  refine ⟨fun Y => ?_, ?_⟩
  · unfold softKernel
    exact Finset.sum_nonneg (fun A _ =>
      mul_nonneg (l411_actProb_nonneg E lab hx0 hx1 X A) (l411_flip_nonneg _ _ X Y))
  · unfold softKernel
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, l411_flip_sum hq, mul_one]
    exact l411_actProb_sum E lab x X

/-! ### Lemma 4.8: the two active hard instances differ only near the root -/

theorem l411_adj_iff (E : SimpleGraph W) (X : W → Fin q) (S1 : Finset (Sym2 W)) (u w : W) :
    (activeGraph E (S1 ∩ satEdges E X)).Adj u w ↔ E.Adj u w ∧ s(u, w) ∈ S1 ∧ X u ≠ X w := by
  simp only [activeGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_inter,
    Set.mem_inter_iff, Finset.mem_coe, satEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨h1, ⟨h2, -, h3⟩, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨h2, h1, h3⟩, h1.ne⟩

theorem l411_list_iff (lab : ι → W × Fin q) (X : W → Fin q) (S2 : Finset ι) (u : W)
    (c : Fin q) :
    c ∈ activeList lab (S2 ∩ satLabels lab X) u ↔ ∀ i ∈ S2, lab i = (u, c) → X u = c := by
  show (∀ i ∈ S2 ∩ satLabels lab X, lab i ≠ (u, c)) ↔ _
  constructor
  · intro h i hi hlab
    by_contra hne
    refine h i (Finset.mem_inter.mpr ⟨hi, ?_⟩) hlab
    simp only [satLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlab]
    exact hne
  · intro h i hi hlab
    obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
    simp only [satLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
    rw [hlab] at hi2
    exact hi2 (h i hi1 hlab)

theorem l411_ncard_eq_sum {β : Type*} [Fintype β] (p : β → Prop) :
    (Set.ncard {b | p b} : ℝ) = ∑ b, if p b then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]

/-- Proposition 4.10 applied to the coin outcome `S`, with `∑_c |N_c|` and `ℓ` bounded by the
coins at the root. -/
theorem l411_hard_step (E : SimpleGraph W) (lab : ι → W × Fin q) (X Y : W → Fin q) (v : W)
    (hv : X v ≠ Y v) (hagree : ∀ u, u ≠ v → X u = Y u) (S : Finset (Sym2 W) × Finset ι) :
    ∃ π : (W → Fin q) × (W → Fin q) → ℝ,
      IsCoupling (flipKernel vigodaProfile (activeGraph E (l411AX E lab X S).1)
          (activeList lab (l411AX E lab X S).2) X)
        (flipKernel vigodaProfile (activeGraph E (l411AX E lab Y S).1)
          (activeList lab (l411AX E lab Y S).2) Y) π ∧
      (Fintype.card W : ℝ) * q * ∑ p, π p * (ham p.1 p.2 - 1) ≤
        11 / 6 * (∑ u, if E.Adj v u ∧ s(v, u) ∈ S.1 then (1 : ℝ) else 0) -
          (q - ∑ i, if (lab i).1 = v ∧ i ∈ S.2 then (1 : ℝ) else 0) := by
  have feasX : IsFeasible (activeGraph E (S.1 ∩ satEdges E X))
      (activeList lab (S.2 ∩ satLabels lab X)) X :=
    ⟨fun u w h => ((l411_adj_iff E X S.1 u w).1 h).2.2,
      fun u => (l411_list_iff lab X S.2 u (X u)).2 (fun _ _ _ => rfl)⟩
  have feasY : IsFeasible (activeGraph E (S.1 ∩ satEdges E Y))
      (activeList lab (S.2 ∩ satLabels lab Y)) Y :=
    ⟨fun u w h => ((l411_adj_iff E Y S.1 u w).1 h).2.2,
      fun u => (l411_list_iff lab Y S.2 u (Y u)).2 (fun _ _ _ => rfl)⟩
  have hEoff : ∀ u w, u ≠ v → w ≠ v → ((activeGraph E (S.1 ∩ satEdges E X)).Adj u w ↔
      (activeGraph E (S.1 ∩ satEdges E Y)).Adj u w) := by
    intro u w hu hw
    rw [l411_adj_iff, l411_adj_iff, hagree u hu, hagree w hw]
  have hLoff : ∀ u, u ≠ v → activeList lab (S.2 ∩ satLabels lab X) u =
      activeList lab (S.2 ∩ satLabels lab Y) u := by
    intro u hu
    ext c
    rw [l411_list_iff, l411_list_iff, hagree u hu]
  have hEroot : ∀ u, X u ≠ X v → X u ≠ Y v → ((activeGraph E (S.1 ∩ satEdges E X)).Adj v u ↔
      (activeGraph E (S.1 ∩ satEdges E Y)).Adj v u) := by
    intro u hua hub
    have hu : u ≠ v := fun h => hua (by rw [h])
    rw [l411_adj_iff, l411_adj_iff, ← hagree u hu]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2, fun h => hub h.symm⟩,
      fun ⟨h1, h2, _⟩ => ⟨h1, h2, fun h => hua h.symm⟩⟩
  have hLroot : ∀ c, c ≠ X v → c ≠ Y v → (c ∈ activeList lab (S.2 ∩ satLabels lab X) v ↔
      c ∈ activeList lab (S.2 ∩ satLabels lab Y) v) := by
    intro c hca hcb
    rw [l411_list_iff, l411_list_iff]
    constructor
    · intro h i hi hlab
      exact absurd (h i hi hlab) (fun e => hca e.symm)
    · intro h i hi hlab
      exact absurd (h i hi hlab) (fun e => hcb e.symm)
  obtain ⟨π, hπ, hb⟩ := proposition_4_10 q (activeGraph E (S.1 ∩ satEdges E X))
    (activeGraph E (S.1 ∩ satEdges E Y)) (activeList lab (S.2 ∩ satLabels lab X))
    (activeList lab (S.2 ∩ satLabels lab Y)) X Y v (X v) (Y v) rfl rfl hv hagree feasX feasY
    hEoff hLoff hEroot hLroot
  refine ⟨π, hπ, hb.trans ?_⟩
  -- `∑_c |N_c|` is at most the number of root edges whose coin is one
  have hN : ∑ c : Fin q, (Set.ncard {u | X u = c ∧ Y u = c ∧
      ((activeGraph E (S.1 ∩ satEdges E X)).Adj v u ∨
        (activeGraph E (S.1 ∩ satEdges E Y)).Adj v u)} : ℝ) ≤
      ∑ u, if E.Adj v u ∧ s(v, u) ∈ S.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_congr rfl (fun c _ => l411_ncard_eq_sum _)]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro u _
    by_cases hQ : E.Adj v u ∧ s(v, u) ∈ S.1
    · rw [if_pos hQ]
      calc _ ≤ ∑ c : Fin q, (if X u = c then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro c _
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact zero_le_one
            · exact le_rfl
        _ = 1 := by
            rw [Finset.sum_ite_eq]
            simp
    · rw [if_neg hQ]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      rintro ⟨-, -, hadj⟩
      apply hQ
      rcases hadj with h | h
      · exact ⟨((l411_adj_iff E X S.1 v u).1 h).1, ((l411_adj_iff E X S.1 v u).1 h).2.1⟩
      · exact ⟨((l411_adj_iff E Y S.1 v u).1 h).1, ((l411_adj_iff E Y S.1 v u).1 h).2.1⟩
  -- `ℓ ≥ q - k`, `k` the number of root labels whose coin is one
  have hl : (q : ℝ) - (∑ i, if (lab i).1 = v ∧ i ∈ S.2 then (1 : ℝ) else 0) ≤
      (Set.ncard (activeList lab (S.2 ∩ satLabels lab X) v ∩
        activeList lab (S.2 ∩ satLabels lab Y) v) : ℝ) := by
    set I := activeList lab (S.2 ∩ satLabels lab X) v ∩
      activeList lab (S.2 ∩ satLabels lab Y) v with hI
    rw [show I = {c | c ∈ I} from rfl, l411_ncard_eq_sum]
    have hbad : ∀ c, (if c ∈ I then (0 : ℝ) else 1) ≤
        ∑ i, if (lab i).1 = v ∧ i ∈ S.2 ∧ (lab i).2 = c then (1 : ℝ) else 0 := by
      intro c
      split_ifs with hc
      · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
      · have hex : ∃ i ∈ S.2, lab i = (v, c) := by
          by_contra hno
          push Not at hno
          apply hc
          exact ⟨(l411_list_iff lab X S.2 v c).2 (fun i hi hlab => absurd hlab (hno i hi)),
            (l411_list_iff lab Y S.2 v c).2 (fun i hi hlab => absurd hlab (hno i hi))⟩
        obtain ⟨i, hi, hlab⟩ := hex
        calc (1 : ℝ) = if (lab i).1 = v ∧ i ∈ S.2 ∧ (lab i).2 = c then (1 : ℝ) else 0 := by
              rw [if_pos ⟨by rw [hlab], hi, by rw [hlab]⟩]
          _ ≤ ∑ j, if (lab j).1 = v ∧ j ∈ S.2 ∧ (lab j).2 = c then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun j => if (lab j).1 = v ∧ j ∈ S.2 ∧ (lab j).2 = c then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    have hsum : ∑ c : Fin q, ∑ i, (if (lab i).1 = v ∧ i ∈ S.2 ∧ (lab i).2 = c then (1 : ℝ)
        else 0) = ∑ i, if (lab i).1 = v ∧ i ∈ S.2 then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (lab i).1 = v ∧ i ∈ S.2
      · rw [if_pos h]
        simp only [h, true_and]
        rw [Finset.sum_ite_eq]
        simp
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro c _
        rw [if_neg]
        tauto
    have hq1 : (q : ℝ) = ∑ c : Fin q, (1 : ℝ) := by simp
    calc (q : ℝ) - (∑ i, if (lab i).1 = v ∧ i ∈ S.2 then (1 : ℝ) else 0)
        = ∑ c : Fin q, (1 : ℝ) - ∑ c : Fin q, ∑ i, (if (lab i).1 = v ∧ i ∈ S.2 ∧ (lab i).2 = c
            then (1 : ℝ) else 0) := by rw [hsum, ← hq1]
      _ ≤ ∑ c : Fin q, (1 : ℝ) - ∑ c : Fin q, (if c ∈ I then (0 : ℝ) else 1) :=
          sub_le_sub_left (Finset.sum_le_sum (fun c _ => hbad c)) _
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          split_ifs <;> ring
  linarith

/-- The averaged estimate for one adjacent pair: glue the conditional couplings of
Proposition 4.10 over the common coins. -/
theorem l411_adjacent {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (E : SimpleGraph W)
    (lab : ι → W × Fin q) (X Y : W → Fin q) (v : W) (hv : X v ≠ Y v)
    (hagree : ∀ u, u ≠ v → X u = Y u) [inst : DecidableEq W] :
    ∃ π : (W → Fin q) × (W → Fin q) → ℝ,
      IsCoupling (softKernel vigodaProfile x E lab X) (softKernel vigodaProfile x E lab Y) π ∧
      (Fintype.card W : ℝ) * q * ∑ p, π p * (ham p.1 p.2 - 1) ≤
        11 / 6 * ((1 - x) * ∑ u, if E.Adj v u then (1 : ℝ) else 0) +
          (1 - x) * (∑ i, if (lab i).1 = v then (1 : ℝ) else 0) - q := by
  obtain rfl : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  choose πS hπS hbS using l411_hard_step E lab X Y v hv hagree
  have hP0 : ∀ S : Finset (Sym2 W) × Finset ι, 0 ≤ l411P E x S :=
    fun S => l411P_nonneg E hx0 hx1 S
  have hsum1 : ∀ S : Finset (Sym2 W) × Finset ι, ∑ p, πS S p = 1 := fun S => (hπS S).1.2
  refine ⟨fun p => ∑ S ∈ l411coin E ι, l411P E x S * πS S p, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro p
    exact Finset.sum_nonneg (fun S _ => mul_nonneg (hP0 S) ((hπS S).1.1 p))
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum1, mul_one]
    exact l411_coin_total E x
  · intro x'
    have hm : ∀ S, ∑ y, πS S (x', y) = flipKernel vigodaProfile
        (activeGraph E (l411AX E lab X S).1) (activeList lab (l411AX E lab X S).2) X x' :=
      fun S => (hπS S).2.1 x'
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hm]
    exact l411_mix E lab x X
      (fun A => flipKernel vigodaProfile (activeGraph E A.1) (activeList lab A.2) X x')
  · intro y'
    have hm : ∀ S, ∑ z, πS S (z, y') = flipKernel vigodaProfile
        (activeGraph E (l411AX E lab Y S).1) (activeList lab (l411AX E lab Y S).2) Y y' :=
      fun S => (hπS S).2.2 y'
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hm]
    exact l411_mix E lab x Y
      (fun A => flipKernel vigodaProfile (activeGraph E A.1) (activeList lab A.2) Y y')
  · have hEN : ∑ S ∈ l411coin E ι, l411P E x S *
        (∑ u, if E.Adj v u ∧ s(v, u) ∈ S.1 then (1 : ℝ) else 0) =
        (1 - x) * ∑ u, if E.Adj v u then (1 : ℝ) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : E.Adj v u
      · simp only [hu, true_and, if_true, mul_one]
        exact l411_coin_edge E x s(v, u) (by simpa using hu)
      · simp [hu]
    have hEk : ∑ S ∈ l411coin E ι, l411P E x S *
        (∑ i, if (lab i).1 = v ∧ i ∈ S.2 then (1 : ℝ) else 0) =
        (1 - x) * ∑ i, if (lab i).1 = v then (1 : ℝ) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : (lab i).1 = v
      · simp only [hi, true_and, if_true, mul_one]
        exact l411_coin_label E x i
      · simp [hi]
    calc (Fintype.card W : ℝ) * q *
          ∑ p, (∑ S ∈ l411coin E ι, l411P E x S * πS S p) * (ham p.1 p.2 - 1)
        = ∑ S ∈ l411coin E ι, l411P E x S *
            ((Fintype.card W : ℝ) * q * ∑ p, πS S p * (ham p.1 p.2 - 1)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun p _ => by ring))
      _ ≤ ∑ S ∈ l411coin E ι, l411P E x S *
            (11 / 6 * (∑ u, if E.Adj v u ∧ s(v, u) ∈ S.1 then (1 : ℝ) else 0) -
              (q - ∑ i, if (lab i).1 = v ∧ i ∈ S.2 then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (hbS S) (hP0 S))
      _ = 11 / 6 * (∑ S ∈ l411coin E ι, l411P E x S *
              (∑ u, if E.Adj v u ∧ s(v, u) ∈ S.1 then (1 : ℝ) else 0)) -
            q * (∑ S ∈ l411coin E ι, l411P E x S) +
            ∑ S ∈ l411coin E ι, l411P E x S *
              (∑ i, if (lab i).1 = v ∧ i ∈ S.2 then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun S _ => by ring)
      _ = _ := by
          rw [hEN, hEk, l411_coin_total]
          ring

end l411_soft

/-! ## The degree bound at the root -/

section l411_degree

variable {V : Type*} [Fintype V]

theorem l411_deg_nat (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (Δ : ℕ)
    (hG : MaxDegLE G Δ) (v : {v // v ∉ Λ}) :
    (Finset.univ.filter (fun u => (freeGraph G Λ).Adj v u)).card +
      (Finset.univ.filter (fun i : FPEdge G Λ => (fpLabel G Λ τ i).1 = v)).card ≤ Δ := by
  set A := Finset.univ.filter (fun u => (freeGraph G Λ).Adj v u) with hA
  set B := Finset.univ.filter (fun i : FPEdge G Λ => (fpLabel G Λ τ i).1 = v) with hB
  have hBv : ∀ i ∈ B, i.1.1 = v.1 := fun i hi =>
    congrArg Subtype.val (Finset.mem_filter.mp hi).2
  have hBinj : Set.InjOn (fun i : FPEdge G Λ => i.1.2) B := by
    intro i hi j hj hij
    exact Subtype.ext (Prod.ext ((hBv i hi).trans (hBv j hj).symm) hij)
  have hdisj : Disjoint (A.map ⟨Subtype.val, Subtype.val_injective⟩)
      (B.image (fun i : FPEdge G Λ => i.1.2)) := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hyA
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hyB
    have hu' : u.1 = y := hu
    have hiΛ : i.1.2 ∈ Λ := i.2.2.1
    rw [hi, ← hu'] at hiΛ
    exact u.2 hiΛ
  have hsub : A.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      B.image (fun i : FPEdge G Λ => i.1.2) ⊆ Finset.univ.filter (G.Adj v.1) := by
    intro y hy
    rw [Finset.mem_union] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy with hy | hy
    · obtain ⟨u, hu, hu'⟩ := Finset.mem_map.mp hy
      have hu'' : u.1 = y := hu'
      rw [← hu'']
      exact (Finset.mem_filter.mp hu).2
    · obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp hy
      rw [← hi', ← hBv i hi]
      exact i.2.2.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_image_of_injOn hBinj] at hcard
  have hN : (G.neighborSet v.1).ncard = (Finset.univ.filter (G.Adj v.1)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
    rfl
  have := hG v.1
  omega

theorem l411_deg (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (Δ : ℕ)
    (hG : MaxDegLE G Δ) (v : {v // v ∉ Λ}) :
    (∑ u, if (freeGraph G Λ).Adj v u then (1 : ℝ) else 0) +
      (∑ i, if (fpLabel G Λ τ i).1 = v then (1 : ℝ) else 0) ≤ Δ := by
  rw [Finset.sum_boole, Finset.sum_boole]
  exact_mod_cast l411_deg_nat G Λ τ Δ hG v

end l411_degree

/-! ## Hamming distance and path coupling -/

section l411_path

variable {W : Type*} [Fintype W] {q : ℕ}

theorem l411_ham_eq (X Y : W → Fin q) :
    ham X Y = ((Finset.univ.filter fun u => X u ≠ Y u).card : ℝ) := by
  unfold ham
  congr 1
  rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]

theorem l411_ham_nonneg (X Y : W → Fin q) : 0 ≤ ham X Y := by
  unfold ham
  positivity

theorem l411_ham_one {X Y : W → Fin q} (h : ham X Y = 1) :
    ∃ v, X v ≠ Y v ∧ ∀ u, u ≠ v → X u = Y u := by
  rw [l411_ham_eq] at h
  have h' : (Finset.univ.filter fun u => X u ≠ Y u).card = 1 := by exact_mod_cast h
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h'
  refine ⟨v, ?_, ?_⟩
  · have : v ∈ Finset.univ.filter fun u => X u ≠ Y u := by
      rw [hv]; exact Finset.mem_singleton_self v
    exact (Finset.mem_filter.mp this).2
  · intro u hu
    by_contra hne
    have : u ∈ Finset.univ.filter fun u => X u ≠ Y u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
    rw [hv, Finset.mem_singleton] at this
    exact hu this

theorem l411_ham_triangle (X Y Z : W → Fin q) : ham X Z ≤ ham X Y + ham Y Z := by
  rw [l411_ham_eq, l411_ham_eq, l411_ham_eq]
  have hsub : (Finset.univ.filter fun u => X u ≠ Z u) ⊆
      (Finset.univ.filter fun u => X u ≠ Y u) ∪ (Finset.univ.filter fun u => Y u ≠ Z u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hu ⊢
    by_contra h
    push Not at h
    exact hu (h.1.trans h.2)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Path coupling along Hamming paths: a bound `c` for adjacent pairs gives `c · Ham` for all
pairs. -/
theorem l411_path [DecidableEq W] (K : Matrix (W → Fin q) (W → Fin q) ℝ)
    (hK : ∀ X, IsDist (K X)) (c : ℝ)
    (hadj : ∀ X Y, ham X Y = 1 → transportDist (fun X Y => ham X Y) (K X) (K Y) ≤ c) :
    ∀ X Y, transportDist (fun X Y => ham X Y) (K X) (K Y) ≤ c * ham X Y := by
  have hd0 : ∀ a b : W → Fin q, 0 ≤ ham a b := fun a b => l411_ham_nonneg a b
  have hdt : ∀ a b c : W → Fin q, ham a c ≤ ham a b + ham b c :=
    fun a b c => l411_ham_triangle a b c
  suffices H : ∀ d : ℕ, ∀ X Y : W → Fin q, (Finset.univ.filter fun u => X u ≠ Y u).card = d →
      transportDist (fun X Y => ham X Y) (K X) (K Y) ≤ c * d by
    intro X Y
    rw [l411_ham_eq]
    exact H _ X Y rfl
  intro d
  induction d with
  | zero =>
    intro X Y hXY
    have hXY' : X = Y := by
      funext u
      by_contra h
      have : u ∈ Finset.univ.filter fun u => X u ≠ Y u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩
      rw [Finset.card_eq_zero.mp hXY] at this
      simp at this
    subst hXY'
    have hc := l411_W_le_cost (ρ := fun X Y => ham X Y) hd0 (l411_diag_coupling (hK X))
    rw [l411_sum_diag] at hc
    have h0 : ∑ y, ham y y * K X y = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      rw [show ham y y = 0 by rw [l411_ham_eq]; simp]
      ring
    rw [h0] at hc
    simpa using hc
  | succ d ih =>
    intro X Y hXY
    obtain ⟨u, hu⟩ : (Finset.univ.filter fun u => X u ≠ Y u).Nonempty := by
      rw [← Finset.card_pos, hXY]
      omega
    have huXY : X u ≠ Y u := (Finset.mem_filter.mp hu).2
    set Z := Function.update X u (Y u) with hZ
    have h1 : ham X Z = 1 := by
      rw [l411_ham_eq]
      have : (Finset.univ.filter fun w => X w ≠ Z w) = {u} := by
        ext w
        by_cases hw : w = u
        · subst hw
          simp [Z, huXY]
        · simp [Z, hw]
      rw [this]
      simp
    have h2 : (Finset.univ.filter fun w => Z w ≠ Y w).card = d := by
      have : (Finset.univ.filter fun w => Z w ≠ Y w) =
          (Finset.univ.filter fun w => X w ≠ Y w).erase u := by
        ext w
        by_cases hw : w = u
        · subst hw
          simp [Z]
        · simp [Z, hw]
      rw [this, Finset.card_erase_of_mem hu, hXY]
      omega
    calc transportDist (fun X Y => ham X Y) (K X) (K Y)
        ≤ transportDist (fun X Y => ham X Y) (K X) (K Z) +
            transportDist (fun X Y => ham X Y) (K Z) (K Y) :=
          l411_W_triangle (ρ := fun X Y => ham X Y) hd0 hdt (hK X) (hK Z) (hK Y)
      _ ≤ c + c * d := add_le_add (hadj X Z h1) (ih Z Y h2)
      _ = c * ((d + 1 : ℕ) : ℝ) := by push_cast; ring

end l411_path

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hq : 0 < q) (hΔ : 0 < Δ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (x : ℝ)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hn : 1 ≤ Fintype.card {v // v ∉ Λ}) :
    (∀ X Y : {v // v ∉ Λ} → Fin q, ham X Y = 1 →
      ∃ π : ({v // v ∉ Λ} → Fin q) × ({v // v ∉ Λ} → Fin q) → ℝ,
        MarkovMixing.IsCoupling (pinnedSoftKernel vigodaProfile x G Λ τ X)
          (pinnedSoftKernel vigodaProfile x G Λ τ Y) π ∧
        (Fintype.card {v // v ∉ Λ} : ℝ) * q * ∑ p, π p * (ham p.1 p.2 - 1) ≤
          11 / 6 * (1 - x) * Δ - q) ∧
      ((11 / 6 : ℝ) * (1 - x) * Δ < q →
        0 < ((q : ℝ) - 11 / 6 * (1 - x) * Δ) / q ∧
        ∀ X Y : {v // v ∉ Λ} → Fin q,
          MarkovMixing.transportDist (fun X Y => ham X Y)
              (pinnedSoftKernel vigodaProfile x G Λ τ X)
              (pinnedSoftKernel vigodaProfile x G Λ τ Y) ≤
            (1 - (((q : ℝ) - 11 / 6 * (1 - x) * Δ) / q) / (Fintype.card {v // v ∉ Λ} : ℝ)) *
              ham X Y) := by
  obtain ⟨hx0, hx1⟩ := hx
  have ht : 0 ≤ 1 - x := by linarith
  have part1 : ∀ X Y : {v // v ∉ Λ} → Fin q, ham X Y = 1 →
      ∃ π : ({v // v ∉ Λ} → Fin q) × ({v // v ∉ Λ} → Fin q) → ℝ,
        MarkovMixing.IsCoupling (pinnedSoftKernel vigodaProfile x G Λ τ X)
          (pinnedSoftKernel vigodaProfile x G Λ τ Y) π ∧
        (Fintype.card {v // v ∉ Λ} : ℝ) * q * ∑ p, π p * (ham p.1 p.2 - 1) ≤
          11 / 6 * (1 - x) * Δ - q := by
    intro X Y hXY
    obtain ⟨v, hv, hagree⟩ := l411_ham_one hXY
    obtain ⟨π, hπ, hb⟩ := l411_adjacent hx0.le hx1 (freeGraph G Λ) (fpLabel G Λ τ) X Y v hv
      hagree
    refine ⟨π, hπ, hb.trans ?_⟩
    have hdeg := l411_deg G Λ τ Δ hG v
    have hdΛ : 0 ≤ ∑ i, if (fpLabel G Λ τ i).1 = v then (1 : ℝ) else 0 :=
      Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hdeg), mul_nonneg ht hdΛ]
  refine ⟨part1, fun hlt => ⟨?_, ?_⟩⟩
  · exact div_pos (by linarith) (by exact_mod_cast hq)
  · apply l411_path (pinnedSoftKernel vigodaProfile x G Λ τ)
      (fun X => l411_soft_dist hq hx0.le hx1 _ _ X)
    intro X Y hXY
    obtain ⟨π, hπ, hb⟩ := part1 X Y hXY
    have hn' : (0 : ℝ) < Fintype.card {v // v ∉ Λ} := by exact_mod_cast hn
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hs : ∑ p, π p * (ham p.1 p.2 - 1) ≤
        (11 / 6 * (1 - x) * Δ - q) / ((Fintype.card {v // v ∉ Λ} : ℝ) * q) := by
      rw [le_div_iff₀ (by positivity)]
      calc (∑ p, π p * (ham p.1 p.2 - 1)) * ((Fintype.card {v // v ∉ Λ} : ℝ) * q)
          = (Fintype.card {v // v ∉ Λ} : ℝ) * q * ∑ p, π p * (ham p.1 p.2 - 1) := by ring
        _ ≤ _ := hb
    have e : (((q : ℝ) - 11 / 6 * (1 - x) * Δ) / q) / (Fintype.card {v // v ∉ Λ} : ℝ) =
        -((11 / 6 * (1 - x) * Δ - q) / ((Fintype.card {v // v ∉ Λ} : ℝ) * q)) := by
      field_simp
      ring
    calc MarkovMixing.transportDist (fun X Y => ham X Y)
          (pinnedSoftKernel vigodaProfile x G Λ τ X) (pinnedSoftKernel vigodaProfile x G Λ τ Y)
        ≤ ∑ p, ham p.1 p.2 * π p := l411_W_le_cost (fun a b => l411_ham_nonneg a b) hπ
      _ = ∑ p, π p * (ham p.1 p.2 - 1) + ∑ p, π p := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 1 - (((q : ℝ) - 11 / 6 * (1 - x) * Δ) / q) / (Fintype.card {v // v ∉ Λ} : ℝ) := by
          rw [hπ.1.2, e]
          linarith
