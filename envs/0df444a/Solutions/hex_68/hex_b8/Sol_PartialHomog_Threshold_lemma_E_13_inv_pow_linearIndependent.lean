-- Prove2me | solution 1 for PartialHomog.Threshold.lemma_E_13_inv_pow_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T23:42:22.664579+00:00
-- url     : https://prove2.me/submissions/e39a8d5f-ecd2-4daa-ac04-f65569bf8137

import Definitions.hex_dd.hex_96.Def_PartialHomog_Threshold_Components
open MvPolynomial PartialHomog.Threshold
open scoped BigOperators
theorem solution {N : ℕ} {ι : Type*} [Fintype ι]
    (lam : ι → MvPolynomial (Fin N) ℝ) (hlin : ∀ G, IsLinearForm (lam G))
    (hne : ∀ G, lam G ≠ 0) (hnp : ∀ G H, G ≠ H → ∀ c : ℝ, lam G ≠ c • lam H)
    (p : ℕ) (hp : 1 ≤ p) :
    LinearIndependent ℝ (fun G => ((algebraMap (MvPolynomial (Fin N) ℝ)
      (FractionRing (MvPolynomial (Fin N) ℝ)) (lam G))⁻¹) ^ p) := by
  classical
  let R := MvPolynomial (Fin N) ℝ
  let K := FractionRing R
  let f := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  have deg i := (show (lam i).IsHomogeneous 1 from hlin i).totalDegree (hne i)
  have prime (i) : Prime (lam i) := by
    apply Irreducible.prime
    apply irreducible_of_totalDegree_eq_one (deg i)
    intro x hx
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    apply hne i
    ext m
    simpa using hx m
  have nodvd (i j) (hij : i ≠ j) : ¬ lam i ∣ lam j := by
    rintro ⟨q,hq⟩
    have hn : q ≠ 0 := by rintro rfl; simp_all
    have hd := congrArg totalDegree hq
    rw [totalDegree_mul_of_isDomain (hne i) hn, deg i, deg j] at hd
    have hq' := (totalDegree_eq_zero_iff_eq_C (p := q)).mp (by omega)
    apply hnp j i hij.symm (q.coeff 0)
    conv_lhs => rw [hq, hq']
    rw [mul_comm, C_mul']
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let D (j : ι) : R := ∏ k ∈ Finset.univ.erase j, lam k ^ p
  have fac j : lam j ^ p * D j = ∏ k, lam k ^ p :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ j)
  have rel : ∑ j, C (c j) * D j = (0 : R) := by
    apply hf
    rw [map_zero, map_sum]
    have h := congrArg (fun z : K => z * f (∏ k, lam k ^ p)) hc
    change (∑ j, c j • (f (lam j))⁻¹ ^ p) * _ = 0 * _ at h
    rw [zero_mul, Finset.sum_mul] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    have nz : f (lam j) ≠ 0 := fun hh => hne j (hf (by simpa using hh))
    rw [← fac j, map_mul, map_mul, map_pow, Algebra.smul_def, inv_pow]
    change _ = (f (C (c j)) * _) * _
    simp [mul_assoc, ← mul_assoc ((f (lam j) ^ p)⁻¹), nz]
  have hd (j) (hji : j ≠ i) : lam i ∣ C (c j) * D j := by
    apply dvd_mul_of_dvd_right
    exact dvd_trans (dvd_pow_self _ (by omega : p ≠ 0))
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at rel
  have hv := Finset.dvd_sum fun j (hj : j ∈ Finset.univ.erase i) => hd j (Finset.ne_of_mem_erase hj)
  have hterm : lam i ∣ C (c i) * D i := by
    apply (dvd_add_left hv).mp
    rw [rel]; exact dvd_zero _
  rcases (prime i).dvd_mul.mp hterm with hl | hr
  · by_contra hn
    exact (prime i).not_unit (isUnit_of_dvd_unit hl ((isUnit_iff_ne_zero.mpr hn).map C))
  · obtain ⟨j,hj,hj'⟩ := ((prime i).dvd_finsetProd_iff _).mp hr
    exact False.elim (nodvd i j (Finset.ne_of_mem_erase hj).symm ((prime i).dvd_of_dvd_pow hj'))
