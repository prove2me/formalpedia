-- Prove2me | solution 1 for HarrowThesis.UnitaryGates.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:53:05.75063+00:00
-- url     : https://prove2.me/submissions/a54dab20-96cf-4075-98b2-93623496c0d9

import Mathlib
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open HarrowThesis.UnitaryGates

namespace P21

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma braket_sum_right {n : ℕ} (u : X → ℂ) (c : Fin n → ℂ) (γ : Fin n → X → ℂ) :
    braket u (fun x => ∑ i, c i * γ i x) = ∑ i, c i * braket u (γ i) := by
  unfold braket
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

lemma braket_star (u v : X → ℂ) : star (braket u v) = braket v u := by
  unfold braket
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => by rw [star_mul', star_star, mul_comm]

lemma linIndep {m : ℕ} {α : Fin m → X → ℂ} (h : IsOrthonormalFamily α) :
    LinearIndependent ℂ α := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h1 : braket (α k) (fun x => ∑ i, g i * α i x) = 0 := by
    have : (fun x => ∑ i, g i * α i x) = 0 := by
      rw [← hg]; funext x; simp
    rw [this]; simp [braket]
  rw [braket_sum_right] at h1
  simpa [h k, Finset.sum_ite_eq] using h1

/-- contraction with `β k` -/
lemma contract {m : ℕ} {ψ : X × Y → ℂ} {lam : Fin m → ℝ} {α : Fin m → X → ℂ}
    {β : Fin m → Y → ℂ} (hS : IsSchmidtForm ψ lam α β) (k : Fin m) (x : X) :
    ∑ y, ψ (x, y) * star (β k y) = ((Real.sqrt (lam k) : ℝ) : ℂ) * α k x := by
  obtain ⟨-, -, hβ, rfl⟩ := hS
  simp only [Finset.sum_apply, Pi.smul_apply, tensorVec, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ i, ∑ y, ((Real.sqrt (lam i) : ℝ) : ℂ) * (α i x * β i y) * star (β k y)
      = ((Real.sqrt (lam i) : ℝ) : ℂ) * α i x * braket (β k) (β i) := by
    intro i
    unfold braket
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp only [this, hβ k]
  simp [Finset.sum_ite_eq]

lemma rho_eq {m : ℕ} {ψ : X × Y → ℂ} {lam : Fin m → ℝ} {α : Fin m → X → ℂ}
    {β : Fin m → Y → ℂ} (hS : IsSchmidtForm ψ lam α β) (x x' : X) :
    ∑ y, ψ (x, y) * star (ψ (x', y)) = ∑ i, (lam i : ℂ) * (α i x * star (α i x')) := by
  have hc := fun k => contract hS k x
  obtain ⟨hl, -, hβ, hψ⟩ := hS
  have e : ∀ y, star (ψ (x', y)) = ∑ i, ((Real.sqrt (lam i) : ℝ) : ℂ) * (star (α i x') * star (β i y)) := by
    intro y
    rw [hψ]
    simp only [Finset.sum_apply, Pi.smul_apply, tensorVec, smul_eq_mul, star_sum, star_mul']
    simp
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ y, ψ (x, y) * (((Real.sqrt (lam i) : ℝ) : ℂ) * (star (α i x') * star (β i y)))
      = ((Real.sqrt (lam i) : ℝ) : ℂ) * star (α i x') * (ψ (x, y) * star (β i y)) := fun y => by ring
  simp only [this]
  rw [← Finset.mul_sum, hc i]
  have hs : ((Real.sqrt (lam i) : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ) = (lam i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl i).le]
  rw [← hs]; ring

/-- sandwich formula -/
lemma sandwich {n : ℕ} (u v : X → ℂ) (w : Fin n → ℂ) (γ : Fin n → X → ℂ) :
    ∑ x, ∑ x', star (u x) * (∑ k, w k * (γ k x * star (γ k x'))) * v x'
      = ∑ k, w k * braket u (γ k) * braket (γ k) v := by
  unfold braket
  have e1 : ∀ x x', star (u x) * (∑ k, w k * (γ k x * star (γ k x'))) * v x'
      = ∑ k, w k * (star (u x) * γ k x) * (star (γ k x') * v x') := by
    intro x x'
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ k, w k * (∑ x, star (u x) * γ k x) * (∑ x', star (γ k x') * v x')
      = ∑ x, ∑ x', w k * (star (u x) * γ k x) * (star (γ k x') * v x') := by
    intro k
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => by ring
  simp only [e1, e2]
  exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm

lemma keyB {m m' : ℕ} {lam : Fin m → ℝ} {lam' : Fin m' → ℝ} {α : Fin m → X → ℂ}
    {α' : Fin m' → X → ℂ} (hα : IsOrthonormalFamily α) (hα' : IsOrthonormalFamily α')
    (hl : ∀ i, 0 < lam i)
    (h : ∀ x x', ∑ i, (lam i : ℂ) * (α i x * star (α i x'))
      = ∑ j, (lam' j : ℂ) * (α' j x * star (α' j x'))) :
    (∀ i j, braket (α i) (α' j) ≠ 0 → lam i = lam' j) ∧
    ∀ i, ∑ j, Complex.normSq (braket (α i) (α' j)) = 1 := by
  have hα1 : ∀ i j, braket (α i) (α j) = if i = j then 1 else 0 := hα
  have hα2 : ∀ i j, braket (α' i) (α' j) = if i = j then 1 else 0 := hα'
  have a : ∀ i j, (lam i : ℂ) * braket (α i) (α' j) = (lam' j : ℂ) * braket (α i) (α' j) := by
    intro i j
    have e1 := sandwich (α i) (α' j) (fun k => (lam k : ℂ)) α
    have e2 := sandwich (α i) (α' j) (fun k => (lam' k : ℂ)) α'
    simp only [h] at e1
    rw [e1] at e2
    simp only [hα1, hα2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ite_mul, zero_mul] at e2
    exact e2
  refine ⟨fun i j hne => ?_, fun i => ?_⟩
  · have := mul_right_cancel₀ hne (a i j)
    exact_mod_cast this
  · have e1 := sandwich (α i) (α i) (fun k => (lam k : ℂ)) α
    have e2 := sandwich (α i) (α i) (fun k => (lam' k : ℂ)) α'
    simp only [h] at e1
    rw [e1] at e2
    simp only [hα1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ite_mul, zero_mul] at e2
    have e3 : (lam i : ℂ) = ∑ j, (lam i : ℂ) * (Complex.normSq (braket (α i) (α' j)) : ℂ) := by
      have : (lam i : ℂ) = ∑ k, (lam' k : ℂ) * braket (α i) (α' k) * braket (α' k) (α i) := by
        exact e2
      conv_lhs => rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← a i j, ← braket_star (α i) (α' j), Complex.normSq_eq_conj_mul_self]
      simp only [Complex.star_def]; ring
    rw [← Finset.mul_sum] at e3
    have hne : (lam i : ℂ) ≠ 0 := by exact_mod_cast (hl i).ne'
    have e4 : (∑ j, (Complex.normSq (braket (α i) (α' j)) : ℂ)) = 1 := by
      have := mul_left_cancel₀ hne ((mul_one (lam i : ℂ)).trans e3)
      exact this.symm
    exact_mod_cast e4

lemma combi {m m' : ℕ} (lam : Fin m → ℝ) (lam' : Fin m' → ℝ) (n : Fin m → Fin m' → ℝ)
    (hr : ∀ i, ∑ j, n i j = 1) (hc : ∀ j, ∑ i, n i j = 1)
    (hn : ∀ i j, n i j ≠ 0 → lam i = lam' j) :
    ∃ π : Fin m ≃ Fin m', ∀ i, lam' (π i) = lam i := by
  classical
  have hcard : ∀ t : ℝ, Fintype.card {i // lam i = t} = Fintype.card {j // lam' j = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : ((Finset.univ.filter (fun i => lam i = t)).card : ℝ)
        = ∑ i ∈ Finset.univ.filter (fun i => lam i = t),
            ∑ j ∈ Finset.univ.filter (fun j => lam' j = t), n i j := by
      rw [Finset.card_eq_sum_ones]; push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hr i]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      by_contra hne
      have := hn i j hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hj (this ▸ hi)
    have h2 : ((Finset.univ.filter (fun j => lam' j = t)).card : ℝ)
        = ∑ j ∈ Finset.univ.filter (fun j => lam' j = t),
            ∑ i ∈ Finset.univ.filter (fun i => lam i = t), n i j := by
      rw [Finset.card_eq_sum_ones]; push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hc j]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      by_contra hne
      have := hn i j hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hi (this ▸ hj)
    rw [Finset.sum_comm] at h2
    exact_mod_cast h1.trans h2.symm
  refine ⟨Equiv.ofFiberEquiv (f := lam) (g := lam') (fun t => Fintype.equivOfCardEq (hcard t)), fun i => ?_⟩
  exact Equiv.ofFiberEquiv_map _ i

lemma mem_span_of_decomp {m l : ℕ} {ψ : X × Y → ℂ} {lam : Fin m → ℝ} {α : Fin m → X → ℂ}
    {β : Fin m → Y → ℂ} (hS : IsSchmidtForm ψ lam α β) (α' : Fin l → X → ℂ) (β' : Fin l → Y → ℂ)
    (h : ψ = ∑ i, tensorVec (α' i) (β' i)) (k : Fin m) :
    α k ∈ Submodule.span ℂ (Set.range α') := by
  have hc := contract hS k
  have hne : ((Real.sqrt (lam k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hS.1 k)).ne'
  have e : α k = (((Real.sqrt (lam k) : ℝ) : ℂ))⁻¹ •
      ∑ i, (∑ y, β' i y * star (β k y)) • α' i := by
    funext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ hne, ← hc x, h]
    simp only [Finset.sum_apply, tensorVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma le_of_decomp {m l : ℕ} {ψ : X × Y → ℂ} {lam : Fin m → ℝ} {α : Fin m → X → ℂ}
    {β : Fin m → Y → ℂ} (hS : IsSchmidtForm ψ lam α β) (α' : Fin l → X → ℂ) (β' : Fin l → Y → ℂ)
    (h : ψ = ∑ i, tensorVec (α' i) (β' i)) : m ≤ l := by
  have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range α)) = m := by
    simpa using finrank_span_eq_card (linIndep hS.2.1)
  have h2 : Submodule.span ℂ (Set.range α) ≤ Submodule.span ℂ (Set.range α') := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem_span_of_decomp hS α' β' h k
  have h3 := Submodule.finrank_mono h2
  have h4 : Module.finrank ℂ (Submodule.span ℂ (Set.range α')) ≤ l := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℂ) α'
  omega

lemma swap_form {m : ℕ} {ψ : X × Y → ℂ} {lam : Fin m → ℝ} {α : Fin m → X → ℂ}
    {β : Fin m → Y → ℂ} (hS : IsSchmidtForm ψ lam α β) :
    IsSchmidtForm (fun z : Y × X => ψ (z.2, z.1)) lam β α := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨h1, h3, h2, ?_⟩
  funext z
  rw [h4]
  simp only [Finset.sum_apply, Pi.smul_apply, tensorVec, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

end P21

open P21 in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (ψ : X × Y → ℂ)
    (hψ : IsUnitVec ψ) {m : ℕ} (lam : Fin m → ℝ) (α : Fin m → X → ℂ) (β : Fin m → Y → ℂ)
    (hS : IsSchmidtForm ψ lam α β) :
    ∑ i, lam i = 1 ∧
    m ≤ min (Fintype.card X) (Fintype.card Y) ∧
    (∀ (m' : ℕ) (lam' : Fin m' → ℝ) (α' : Fin m' → X → ℂ) (β' : Fin m' → Y → ℂ),
      IsSchmidtForm ψ lam' α' β' → ∃ π : Fin m ≃ Fin m', ∀ i, lam' (π i) = lam i) ∧
    (∀ (l : ℕ) (α' : Fin l → X → ℂ) (β' : Fin l → Y → ℂ),
      ψ = ∑ i, tensorVec (α' i) (β' i) → m ≤ l) ∧
    schmidtNumber ψ = m := by
  have hmin : ∀ (l : ℕ) (α' : Fin l → X → ℂ) (β' : Fin l → Y → ℂ),
      ψ = ∑ i, tensorVec (α' i) (β' i) → m ≤ l := fun l α' β' h => le_of_decomp hS α' β' h
  refine ⟨?_, ?_, ?_, hmin, ?_⟩
  · -- normalisation
    have h1 : ∑ x, ∑ y, ψ (x, y) * star (ψ (x, y)) = 1 := by
      have : (∑ z : X × Y, (Complex.normSq (ψ z) : ℂ)) = 1 := by exact_mod_cast hψ
      rw [Fintype.sum_prod_type] at this
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.mul_conj]
    simp only [rho_eq hS] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∀ i, ∑ x, (lam i : ℂ) * (α i x * star (α i x)) = (lam i : ℂ) := by
      intro i
      rw [← Finset.mul_sum]
      have := hS.2.1 i i
      unfold braket at this
      simp only [if_true] at this
      have e : ∑ x, α i x * star (α i x) = 1 := by
        rw [← this]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [e, mul_one]
    simp only [h2] at h1
    exact_mod_cast h1
  · refine le_min ?_ ?_
    · have := (linIndep hS.2.1).fintype_card_le_finrank
      simpa using this
    · have := (linIndep hS.2.2.1).fintype_card_le_finrank
      simpa using this
  · intro m' lam' α' β' hS'
    have hρ : ∀ x x', ∑ i, (lam i : ℂ) * (α i x * star (α i x'))
        = ∑ j, (lam' j : ℂ) * (α' j x * star (α' j x')) := fun x x' => by
      rw [← rho_eq hS, ← rho_eq hS']
    obtain ⟨a1, b1⟩ := keyB hS.2.1 hS'.2.1 hS.1 hρ
    obtain ⟨a2, b2⟩ := keyB hS'.2.1 hS.2.1 hS'.1 (fun x x' => (hρ x x').symm)
    have hsym : ∀ i j, Complex.normSq (braket (α' j) (α i)) = Complex.normSq (braket (α i) (α' j)) := by
      intro i j
      rw [← braket_star (α i) (α' j), Complex.star_def, Complex.normSq_conj]
    refine combi lam lam' (fun i j => Complex.normSq (braket (α i) (α' j))) b1 ?_ ?_
    · intro j
      rw [← b2 j]
      exact Finset.sum_congr rfl fun i _ => (hsym i j).symm
    · intro i j hne
      apply a1
      intro h0
      exact hne (by simp [h0])
  · unfold schmidtNumber
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨fun i => ((Real.sqrt (lam i) : ℝ) : ℂ) • α i, β, ?_⟩
      rw [hS.2.2.2]
      refine Finset.sum_congr rfl fun i _ => ?_
      funext z
      simp only [Pi.smul_apply, tensorVec, smul_eq_mul]
      ring
    · apply le_csInf
      · exact ⟨m, fun i => ((Real.sqrt (lam i) : ℝ) : ℂ) • α i, β, by
          rw [hS.2.2.2]
          refine Finset.sum_congr rfl fun i _ => ?_
          funext z
          simp only [Pi.smul_apply, tensorVec, smul_eq_mul]
          ring⟩
      · rintro l ⟨α', β', h⟩
        exact hmin l α' β' h
