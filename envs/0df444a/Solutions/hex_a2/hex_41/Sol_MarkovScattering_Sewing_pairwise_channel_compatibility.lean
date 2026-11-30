-- Prove2me | solution 1 for MarkovScattering.Sewing.pairwise_channel_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:44:22.382314+00:00
-- url     : https://prove2.me/submissions/25eef582-a52a-4a88-87c3-0cac7d654770

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

open scoped BigOperators
open MvPolynomial

namespace MarkovScattering.Sewing

private theorem prime_product_dvd
    {R ι : Type*} [CommRing R] [IsDomain R] (P : ι → R) (s : Finset ι)
    (hprime : ∀ i ∈ s, Prime (P i))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬P i ∣ P j)
    (x : R) (hx : ∀ i ∈ s, P i ∣ x) :
    (∏ i ∈ s, P i) ∣ x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨y, rfl⟩ := hx a (Finset.mem_insert_self a s)
    have hy (i) (hi : i ∈ s) : P i ∣ y := by
      have his : i ∈ insert a s := Finset.mem_insert_of_mem hi
      exact ((hprime i his).dvd_mul.mp (hx i his)).resolve_left
        (hsep i his a (Finset.mem_insert_self a s) (by rintro rfl; exact ha hi))
    obtain ⟨z, rfl⟩ := ih (fun i hi => hprime i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) _ hy
    rw [Finset.prod_insert ha, ← mul_assoc]
    exact dvd_mul_right _ _

private theorem glue_from_face_product
    {R ι : Type*} [CommRing R] [Fintype ι] (L g : ι → R)
    (productRule : ∀ (s : Finset ι) i, i ∉ s → ∀ x : R,
      (∀ j ∈ s, ∃ U V, x = L i * U + L j * V) →
        ∃ U V, x = L i * U + (∏ j ∈ s, L j) * V) :
    (∃ F, ∀ i, L i ∣ F - g i) ↔ ∀ i j, ∃ U V, g i - g j = L i * U + L j * V := by
  classical
  constructor
  · rintro ⟨F, hF⟩ i j
    obtain ⟨U, hU⟩ := hF i
    obtain ⟨V, hV⟩ := hF j
    refine ⟨-U, V, ?_⟩
    calc
      g i - g j = -(F - g i) + (F - g j) := by ring
      _ = _ := by rw [hU, hV]; ring
  · intro agree
    suffices ∀ s : Finset ι, ∃ F, ∀ i ∈ s, L i ∣ F - g i by
      obtain ⟨F, hF⟩ := this Finset.univ
      exact ⟨F, fun i => hF i (Finset.mem_univ i)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨F, hF⟩ := ih
      have hc (j) (hj : j ∈ s) : ∃ U V, g i - F = L i * U + L j * V := by
        obtain ⟨U, V, huv⟩ := agree i j
        obtain ⟨W, hw⟩ := hF j hj
        refine ⟨U, V - W, ?_⟩
        calc
          g i - F = (g i - g j) - (F - g j) := by ring
          _ = _ := by rw [huv, hw]; ring
      obtain ⟨U, V, hUV⟩ := productRule s i hi _ hc
      refine ⟨F + (∏ j ∈ s, L j) * V, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine ⟨-U, ?_⟩
        calc
          F + (∏ j ∈ s, L j) * V - g j = -(g j - F) + (∏ j ∈ s, L j) * V := by ring
          _ = _ := by rw [hUV]; ring
      · have hProd : L j ∣ ∏ k ∈ s, L k := Finset.dvd_prod_of_mem _ hj
        have hProd' : L j ∣ (∏ k ∈ s, L k) * V := hProd.trans (dvd_mul_right _ _)
        convert dvd_add (hF j hj) hProd' using 1
        ring

private noncomputable def lin {K : Type*} [Field K] {d : ℕ} (v : Fin d → K) :
    MvPolynomial (Fin d) K := ∑ j, C (v j) * X j

private theorem lin_smul {K : Type*} [Field K] {d : ℕ} (a : K) (v : Fin d → K) :
    C a * lin v = lin (fun j => a * v j) := by
  simp only [lin, Finset.mul_sum, map_mul, mul_assoc]

private theorem lin_sub {K : Type*} [Field K] {d : ℕ} (v w : Fin d → K) :
    lin v - lin w = lin (fun j => v j - w j) := by
  simp only [lin, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem lin_coeff {K : Type*} [Field K] {d : ℕ} (v : Fin d → K) (j : Fin d) :
    coeff (Finsupp.single j 1) (lin v) = v j := by
  classical
  rw [lin, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul]
  · intro b _ hb
    have hsingle : Finsupp.single b 1 ≠ Finsupp.single j (1 : ℕ) := by
      intro h
      exact hb ((Finsupp.single_left_inj Nat.one_ne_zero).mp h)
    simp [coeff_C_mul, coeff_X, hsingle]
  · simp

private theorem lin_prime {K : Type*} [Field K] {d : ℕ} (v : Fin d → K)
    (hne : ∃ j, v j ≠ 0) :
    Prime (lin v) := by
  classical
  let w : Fin d →₀ K := Finsupp.equivFunOnFinite.symm v
  have hw (j) : w j = v j := rfl
  have hlin : sumSMulX w = lin v := by
    rw [sumSMulX, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp only [Algebra.smul_def, algebraMap_eq, hw, lin]
    · simp
  rw [← hlin]
  obtain ⟨j, hj⟩ := hne
  apply Irreducible.prime
  apply irreducible_sumSMulX
  · exact ⟨j, Finsupp.mem_support_iff.mpr (by simpa [hw] using hj)⟩
  · intro r hr
    exact isUnit_iff_ne_zero.mpr fun hrz => hj (by simpa [hw, hrz] using hr j)

private theorem lin_dvd_proportional {K : Type*} [Field K] {d : ℕ} (v w : Fin d → K)
    (hv : ∃ j, v j ≠ 0) (hw : ∃ j, w j ≠ 0)
    (h : lin v ∣ lin w) :
    ∃ c : K, ∀ j, w j = c * v j := by
  have degree (x : Fin d → K) (hn : ∃ j, x j ≠ 0) :
      (lin x).totalDegree = 1 := by
    apply le_antisymm
    · unfold lin
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simp)
    · obtain ⟨i, hi⟩ := hn
      have hm : Finsupp.single i 1 ∈ (lin x).support := by
        rwa [mem_support_iff, lin_coeff]
      simpa only [Finsupp.sum_single_index, Nat.one_mul] using (le_totalDegree hm)
  obtain ⟨q, hq⟩ := h
  have hv0 : lin v ≠ 0 := (lin_prime v hv).ne_zero
  have hw0 : lin w ≠ 0 := (lin_prime w hw).ne_zero
  have hq0 : q ≠ 0 := by
    intro hz
    exact hw0 (by rw [hq, hz, mul_zero])
  have hdeg : q.totalDegree = 0 := by
    have hdeg := congrArg totalDegree hq
    rw [degree w hw, totalDegree_mul_of_isDomain hv0 hq0, degree v hv] at hdeg
    omega
  have hc : lin w = lin v * C (coeff 0 q) :=
    hq.trans (congrArg (fun z => lin v * z) (totalDegree_eq_zero_iff_eq_C.mp hdeg))
  refine ⟨coeff 0 q, fun j => ?_⟩
  rw [← lin_coeff w j, hc, mul_comm, coeff_C_mul, lin_coeff]


private theorem dvd_sub_aeval {K : Type*} [Field K] {d : ℕ}
    (P : MvPolynomial (Fin d) K) (f : Fin d → MvPolynomial (Fin d) K)
    (hv : ∀ i, P ∣ X i - f i) (q : MvPolynomial (Fin d) K) :
    P ∣ q - aeval f q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq]
  | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
  | mul_X q i hq =>
      rw [map_mul, aeval_X]
      have hid : q * X i - aeval f q * f i =
          (q - aeval f q) * X i + aeval f q * (X i - f i) := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_right (hv i) _)

private theorem face_product_rule
    {K : Type*} [Field K] {d m : ℕ} (hm : 3 ≤ m)
    (normal : Fin m → Fin d → K)
    (hind : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → ∀ u v w : K,
      (∀ r, u * normal i r + v * normal j r + w * normal k r = 0) →
      u = 0 ∧ v = 0 ∧ w = 0)
    (s : Finset (Fin m)) (k : Fin m) (hk : k ∉ s) (x : MvPolynomial (Fin d) K)
    (hx : ∀ j ∈ s, ∃ U V, x = lin (normal k) * U + lin (normal j) * V) :
    ∃ U V, x = lin (normal k) * U + (∏ j ∈ s, lin (normal j)) * V := by
  classical
  have third (i j : Fin m) : ∃ l, l ≠ i ∧ l ≠ j := by
    by_contra! no
    have hs : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := by
      intro l _
      by_cases h : l = i
      · simp [h]
      · simp [no l h]
    have he := Finset.card_le_card hs
    have hcard : ({i, j} : Finset (Fin m)).card ≤ 2 := by
      simpa using Finset.card_insert_le i ({j} : Finset (Fin m))
    simp only [Finset.card_univ, Fintype.card_fin] at he
    omega
  have hnz : ∃ r, normal k r ≠ 0 := by
    by_contra! h
    obtain ⟨i, hki, _⟩ := third k k
    obtain ⟨j, hkj, hij⟩ := third k i
    have := (hind k i j hki.symm hkj.symm hij.symm 1 0 0 (by simp [h])).1
    exact one_ne_zero this
  obtain ⟨r, hr⟩ := hnz
  let β (i : Fin m) : K := normal i r * (normal k r)⁻¹
  let proj (i : Fin m) (j : Fin d) : K := normal i j - β i * normal k j
  let f (j : Fin d) : MvPolynomial (Fin d) K :=
    X j - if j = r then C ((normal k r)⁻¹) * lin (normal k) else 0
  let φ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K := aeval f
  have hφ (i : Fin m) : φ (lin (normal i)) = lin (proj i) := by
    change aeval f (lin (normal i)) = lin (fun j => normal i j - β i * normal k j)
    rw [← lin_sub, ← lin_smul]
    simp only [lin, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, f, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single r]
    · simp [β, map_mul, mul_assoc]
    · intro j _ hj
      simp [hj]
    · simp
  have h0 : φ (lin (normal k)) = 0 := by
    rw [hφ]
    have hβ : β k = 1 := mul_inv_cancel₀ hr
    simp [proj, hβ, lin]
  have hmod (q : MvPolynomial (Fin d) K) : lin (normal k) ∣ q - φ q := by
    apply dvd_sub_aeval _ f
    intro j
    by_cases hj : j = r
    · refine ⟨C ((normal k r)⁻¹), ?_⟩
      simp [f, hj, mul_comm]
    · simp [f, hj]
  have proj_nonzero (i : Fin m) (hi : i ≠ k) : ∃ j, proj i j ≠ 0 := by
    by_contra! hz
    obtain ⟨l, hli, hlk⟩ := third i k
    have ht (j : Fin d) : 1 * normal i j + (-β i) * normal k j + 0 * normal l j = 0 := by
      simpa [proj, sub_eq_add_neg] using hz j
    exact one_ne_zero (hind i k l hi hli.symm hlk.symm 1 (-β i) 0 ht).1
  have hprime (i) (hi : i ∈ s) : Prime (lin (proj i)) :=
    lin_prime _ (proj_nonzero i (fun e => hk (e ▸ hi)))
  have hsep (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≠ j) : ¬lin (proj i) ∣ lin (proj j) := by
    intro hd
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    have hjk : j ≠ k := fun e => hk (e ▸ hj)
    obtain ⟨c, hc⟩ := lin_dvd_proportional _ _ (proj_nonzero i hik) (proj_nonzero j hjk) hd
    have ht (r : Fin d) :
        1 * normal j r + (-c) * normal i r + (c * β i - β j) * normal k r = 0 := by
      calc
        _ = proj j r - c * proj i r := by dsimp [proj]; ring
        _ = 0 := by rw [hc r, sub_self]
    exact one_ne_zero (hind j i k hij.symm hjk hik 1 (-c) (c * β i - β j) ht).1
  have hx' (i) (hi : i ∈ s) : lin (proj i) ∣ φ x := by
    obtain ⟨U, V, hUV⟩ := hx i hi
    refine ⟨φ V, ?_⟩
    rw [hUV, map_add, map_mul, map_mul, h0, zero_mul, zero_add, hφ]
  obtain ⟨V, hV⟩ := prime_product_dvd (fun i => lin (proj i)) s hprime hsep _ hx'
  let P : MvPolynomial (Fin d) K := ∏ j ∈ s, lin (normal j)
  have hprod : φ P = ∏ j ∈ s, lin (proj j) := by
    simp only [P, map_prod, hφ]
  have hxmod : lin (normal k) ∣ x - P * V := by
    have hid : x - P * V = (x - φ x) - (P - φ P) * V := by
      rw [hV, hprod]
      ring
    rw [hid]
    exact dvd_sub (hmod x) (dvd_mul_of_dvd_left (hmod P) _)
  obtain ⟨U, hU⟩ := hxmod
  refine ⟨U, V, ?_⟩
  change x = _ + P * V
  calc
    x = (x - P * V) + P * V := by ring
    _ = _ := by rw [hU]

end MarkovScattering.Sewing

open MarkovScattering.Sewing

theorem solution
    {K : Type*} [Field K] {d m : ℕ} (hm : 3 ≤ m)
    (normal : Fin m → Fin d → K)
    (hind : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → ∀ u v w : K,
      (∀ r, u * normal i r + v * normal j r + w * normal k r = 0) →
      u = 0 ∧ v = 0 ∧ w = 0)
    (g : Fin m → MvPolynomial (Fin d) K) :
    let L : Fin m → MvPolynomial (Fin d) K :=
      fun i => ∑ r, MvPolynomial.C (normal i r) * MvPolynomial.X r
    (∃ F, ∀ i, L i ∣ F - g i) ↔
    ∀ i j, ∃ U V, g i - g j = L i * U + L j * V := by
  exact MarkovScattering.Sewing.glue_from_face_product (lin ∘ normal) g (face_product_rule hm normal hind)

