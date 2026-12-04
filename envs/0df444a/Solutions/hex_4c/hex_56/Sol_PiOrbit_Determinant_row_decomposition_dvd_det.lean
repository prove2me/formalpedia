-- Prove2me | solution 1 for PiOrbit.Determinant.row_decomposition_dvd_det
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-03T22:42:54.605213+00:00
-- url     : https://prove2.me/submissions/5a4e323b-cb14-42a8-92e8-095434657387

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A common integer-power divisor survives a multilinear expansion of the rows
of a determinant. The base need not be prime. -/
open Finset Matrix

namespace PiDetProof

theorem shared_power_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J]
    (b : R) (L : ℕ) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (hL : ∀ f : I → J, Function.Injective f → L ≤ ∑ i, e i (f i)) :
    b ^ L ∣ Matrix.det (fun i => ∑ j, (b ^ e i j * c i j) • v j) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  change b^L ∣ D.toMultilinearMap (fun i => ∑ j, (b ^ e i j * c i j) • v j)
  rw [D.toMultilinearMap.map_sum]
  refine Finset.dvd_sum (fun f _ => ?_)
  change b ^ L ∣ D (fun i => (b^e i (f i) * c i (f i)) • v (f i))
  rw [D.map_smul_univ, smul_eq_mul]
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow b (hL f hf)) _) _
  · obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hf
    have H : D (fun i => v (f i)) = 0 :=
      D.map_eq_zero_of_eq _ (congrArg v hik) hne
    simp [H]

/-- An injective choice of labels spends a prescribed minimum total weight:
at most `bad.card` labels can have weight below the threshold. Row-specific
initial powers may be subtracted from the result. -/
theorem weight_budget {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (cost : J → ℕ) (offset : I → ℕ) (A : ℕ) (bad : Finset J)
    (hbad : ∀ j ∉ bad, A ≤ cost j) (f : I → J) (hf : Function.Injective f) :
    (Fintype.card I - bad.card) * A - ∑ i, offset i ≤
      ∑ i, (cost (f i) - offset i) := by
  classical
  let good := univ.filter (fun i : I => f i ∉ bad)
  let low := univ.filter (fun i : I => f i ∈ bad)
  have hl : low.card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun i hi => (mem_filter.mp hi).2
    · exact hf.injOn
  have hcard : good.card + low.card = Fintype.card I := by
    simpa [good, low, add_comm] using
      (Finset.card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => f i ∈ bad))
  have hbase : (Fintype.card I - bad.card) * A ≤ ∑ i, cost (f i) := calc
    _ ≤ good.card * A := by gcongr; omega
    _ = ∑ _i ∈ good, A := by simp
    _ ≤ ∑ i ∈ good, cost (f i) :=
      sum_le_sum (fun i hi => hbad (f i) (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  apply Nat.sub_le_of_le_add
  apply hbase.trans
  rw [← sum_add_distrib]
  exact sum_le_sum (fun _ _ => by omega)

theorem capacity_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b : R) (A : ℕ) (cost : J → ℕ) (offset : I → ℕ)
    (c : I → J → R) (v : J → I → R) (bad : Finset J)
    (hbad : ∀ j ∉ bad, A ≤ cost j) :
    b^((Fintype.card I - bad.card) * A - ∑ i, offset i) ∣
      Matrix.det (fun i => ∑ j, (b ^ (cost j - offset i) * c i j) • v j) :=
  shared_power_dvd_det b _ _ c v (weight_budget cost offset A bad hbad)


end PiDetProof
open PiDetProof
theorem solution {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : Matrix I I R) (b : R) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (cost : J → ℕ) (offset : I → ℕ) (A : ℕ) (bad : Finset J)
    (hrow : ∀ i, U i = ∑ j, (b ^ e i j * c i j) • v j)
    (hexp : ∀ i j, c i j ≠ 0 → e i j = cost j - offset i)
    (hbad : ∀ j ∉ bad, A ≤ cost j) :
    b ^ ((Fintype.card I - bad.card) * A - ∑ i, offset i) ∣ U.det := by
  have hU : U = fun i => ∑ j, (b ^ (cost j - offset i) * c i j) • v j := by
    funext i
    rw [hrow]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hc : c i j = 0
    · simp [hc]
    · rw [hexp i j hc]
  rw [hU]
  exact capacity_dvd_det b A cost offset c v bad hbad
