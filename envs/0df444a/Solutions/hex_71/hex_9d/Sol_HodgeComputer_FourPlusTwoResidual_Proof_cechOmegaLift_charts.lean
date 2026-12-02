-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:13:06.794156+00:00
-- url     : https://prove2.me/submissions/2d5a9ac0-3c77-42f2-8d48-197ca5325db7

import Definitions.hex_94.hex_3b.Def_HodgeComputerFPT_CechOmegaLift_Charts

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section ChartsProof

open FptNormContactMap

private theorem mv_euler {K : Type*} [CommRing K] {p : MvPolynomial (Fin 4) K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j p = (n : K) • p := by
  ext m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have hterm : ∀ j : Fin 4,
      (MvPolynomial.X j * MvPolynomial.pderiv j p).coeff m = (m j : K) * p.coeff m := by
    intro j
    rw [MvPolynomial.coeff_X_mul']
    by_cases h0 : m j = 0
    · have hnot : ¬ (Finsupp.single j 1 ≤ m) := by
        intro hle
        have := hle j
        simp only [Finsupp.single_eq_same] at this
        omega
      simp [h0]
    · have hmem : j ∈ m.support := Finsupp.mem_support_iff.mpr h0
      have hle : Finsupp.single j 1 ≤ m := by
        intro k
        by_cases hjk : k = j
        · subst hjk; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hjk]
      simp only [hmem, ↓reduceIte, MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single j 1 + Finsupp.single j 1 = m := tsub_add_cancel_of_le hle
      have hval : ((m - Finsupp.single j 1 : Fin 4 →₀ ℕ) j) + 1 = m j := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have hvalK : (((m - Finsupp.single j 1 : Fin 4 →₀ ℕ) j : K) + 1) = (m j : K) := by
        rw [← Nat.cast_add_one]; exact congrArg Nat.cast hval
      rw [hadd, hvalK, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hpc : p.coeff m = 0
  · rw [hpc, mul_zero, mul_zero]
  · have hdeg := hp hpc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hcast : (∑ j : Fin 4, (m j : K)) = (n : K) := by
      rw [← Nat.cast_sum, hdeg]
    rw [hcast]

private theorem kaehler_D_pow {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a : A) (n : ℕ) :
    KaehlerDifferential.D K A (a ^ n) = ((n : A) * a ^ (n - 1)) • KaehlerDifferential.D K A a := by
  induction n with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, smul_smul]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [← add_smul]
      congr 1
      rw [pow_succ]
      ring

private theorem kaehler_D_aeval {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (y : Fin 4 → A) (p : MvPolynomial (Fin 4) K) :
    KaehlerDifferential.D K A (MvPolynomial.aeval y p) =
      ∑ j : Fin 4, MvPolynomial.aeval y (MvPolynomial.pderiv j p) • KaehlerDifferential.D K A (y j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C,
      map_zero, zero_smul, Finset.sum_const_zero]
  | add u v hu hv =>
    simp only [map_add, hu, hv, add_smul, Finset.sum_add_distrib]
  | mul_X u i ih =>
    have hterm : ∀ j : Fin 4,
        MvPolynomial.aeval y (MvPolynomial.pderiv j (u * MvPolynomial.X i)) • KaehlerDifferential.D K A (y j) =
        (y i * MvPolynomial.aeval y (MvPolynomial.pderiv j u)) • KaehlerDifferential.D K A (y j) +
        (if j = i then MvPolynomial.aeval y u • KaehlerDifferential.D K A (y i) else 0) := by
      intro j
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases hij : j = i
      · subst hij
        simp only [Pi.single_eq_same, mul_one, map_add, map_mul, MvPolynomial.aeval_X,
          add_smul, ↓reduceIte]
        abel
      · have hji : i ≠ j := Ne.symm hij
        simp only [Pi.single_eq_of_ne hji, mul_zero, zero_add, map_mul, MvPolynomial.aeval_X,
          hij, ↓reduceIte, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hite : ∑ j : Fin 4,
        (if j = i then MvPolynomial.aeval y u • KaehlerDifferential.D K A (y i) else 0) =
        MvPolynomial.aeval y u • KaehlerDifferential.D K A (y i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hite, map_mul, MvPolynomial.aeval_X, Derivation.leibniz, ih, Finset.smul_sum]
    simp_rw [smul_smul]
    abel

section WeightedRingProof

variable {K : Type} [CommRing K]
variable (H : MvPolynomial (Fin 4) K)

theorem euler_G_hom {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s) = 0 := by
  rw [Fin.sum_univ_five]
  have hbase : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j) *
      CyclicGradRing.ofBase (MvPolynomial.pderiv j H) = (6 : K) • CyclicGradRing.ofBase H := by
    have h1 := congrArg (CyclicGradRing.ofBase (H := H)) (mv_euler hH)
    rw [map_sum] at h1
    simp only [map_mul] at h1
    rw [h1]
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]
  have hu : ((2 : ℕ) : K) • (CyclicGradRing.uGen (K := K) (H := H) *
      ((3 : K) • CyclicGradRing.uGen ^ 2)) = -((6 : K) • CyclicGradRing.ofBase H) := by
    rw [mul_smul_comm, smul_smul, ← pow_succ', CyclicGradRing.uGen_cube, smul_neg]
    norm_num
  change ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 0) * CyclicGradRing.ofBase (MvPolynomial.pderiv 0 H)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 1) * CyclicGradRing.ofBase (MvPolynomial.pderiv 1 H)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 2) * CyclicGradRing.ofBase (MvPolynomial.pderiv 2 H)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 3) * CyclicGradRing.ofBase (MvPolynomial.pderiv 3 H)) +
      ((2 : ℕ) : K) • (CyclicGradRing.uGen * ((3 : K) • CyclicGradRing.uGen ^ 2)) = 0
  simp only [Nat.cast_one, one_smul]
  rw [Fin.sum_univ_four] at hbase
  rw [hbase, hu, add_neg_cancel]

theorem euler_R_hom {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * R_deriv H P4 s) = (6 : K) • R_hom H P4 := by
  rw [Fin.sum_univ_five]
  have hbase : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j) *
      (CyclicGradRing.ofBase (MvPolynomial.pderiv j P4) * CyclicGradRing.uGen) =
      (4 : K) • R_hom H P4 := by
    have h1 := congrArg (fun p => CyclicGradRing.ofBase (H := H) p * CyclicGradRing.uGen) (mv_euler hP4)
    rw [map_sum, Finset.sum_mul] at h1
    have h2 : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j * MvPolynomial.pderiv j P4) * CyclicGradRing.uGen =
        ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j) *
          (CyclicGradRing.ofBase (MvPolynomial.pderiv j P4) * CyclicGradRing.uGen) :=
      Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
    rw [← h2, h1, R_hom]
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.uGen]
  change ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 0) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 0 P4) * CyclicGradRing.uGen)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 1) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 1 P4) * CyclicGradRing.uGen)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 2) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 2 P4) * CyclicGradRing.uGen)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 3) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 3 P4) * CyclicGradRing.uGen)) +
      ((2 : ℕ) : K) • (CyclicGradRing.uGen * CyclicGradRing.ofBase P4) = (6 : K) • R_hom H P4
  simp only [Nat.cast_one, one_smul]
  rw [Fin.sum_univ_four] at hbase
  rw [hbase, mul_comm CyclicGradRing.uGen, ← R_hom, ← add_smul]
  norm_num

private lemma mv_pderiv_comm {σ R : Type*} [CommSemiring R] (i j : σ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f k hf =>
    by_cases h1 : k = i <;> by_cases h2 : k = j
    · subst h1; subst h2; rfl
    · subst h1
      simp [MvPolynomial.pderiv_X_of_ne h2, hf, add_comm]
    · subst h2
      simp [MvPolynomial.pderiv_X_of_ne h1, hf, add_comm]
    · simp [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2, hf]

theorem G_deriv_symm (i s : Fin 5) : G_deriv H i s = G_deriv H s i := by
  unfold G_deriv
  by_cases hi : i.val < 4 <;> by_cases hs : s.val < 4
  · simp only [hi, hs, ↓reduceDIte]
    exact congrArg CyclicGradRing.ofBase (mv_pderiv_comm _ _ H)
  · have hs4 : s = 4 := Fin.ext (by omega)
    have hi4 : i ≠ 4 := fun h => by subst h; omega
    simp [hi, hs, hi4]
  · have hi4 : i = 4 := Fin.ext (by omega)
    have hs4 : s ≠ 4 := fun h => by subst h; omega
    simp [hi, hs, hs4]
  · have hi4 : i = 4 := Fin.ext (by omega)
    have hs4 : s = 4 := Fin.ext (by omega)
    simp [hi4, hs4]

theorem euler_G_deriv {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (i : Fin 5) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_deriv H i s) =
      ((6 - wt5 i : ℕ) : K) • G_hom H i := by
  by_cases hi : i.val < 4
  · let i' : Fin 4 := ⟨i.val, hi⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    have hwi : wt5 i = 1 := by revert hi; fin_cases i <;> decide
    rw [Fin.sum_univ_five, hwi]
    have hbase := congrArg (CyclicGradRing.ofBase (H := H)) (mv_euler (mv_pderiv_isHomogeneous hH i'))
    rw [map_sum, Fin.sum_univ_four] at hbase
    simp only [map_mul] at hbase
    have h4 : G_deriv H i 4 = 0 := by simp [G_deriv, hi]
    have hcs : ∀ k : Fin 4, G_deriv H i k.castSucc =
        CyclicGradRing.ofBase (MvPolynomial.pderiv k (MvPolynomial.pderiv i' H)) := fun k => by
      simp [G_deriv, hi, k.isLt, i']
    have hG : G_hom H i = CyclicGradRing.ofBase (MvPolynomial.pderiv i' H) := by
      rw [hi_eq, G_hom_castSucc]
    rw [hG, h4, mul_zero, smul_zero, add_zero]
    change ((1 : ℕ) : K) • (Z_hom H (0 : Fin 4).castSucc * G_deriv H i (0 : Fin 4).castSucc) +
        ((1 : ℕ) : K) • (Z_hom H (1 : Fin 4).castSucc * G_deriv H i (1 : Fin 4).castSucc) +
        ((1 : ℕ) : K) • (Z_hom H (2 : Fin 4).castSucc * G_deriv H i (2 : Fin 4).castSucc) +
        ((1 : ℕ) : K) • (Z_hom H (3 : Fin 4).castSucc * G_deriv H i (3 : Fin 4).castSucc) = _
    simp only [Nat.cast_one, one_smul, Z_hom_castSucc, hcs]
    rw [hbase]
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]
  · have hi4 : i = 4 := Fin.ext (by omega)
    subst hi4
    rw [Fin.sum_univ_five]
    have h0 : G_deriv H 4 0 = 0 := by simp [G_deriv]
    have h1 : G_deriv H 4 1 = 0 := by simp [G_deriv]
    have h2 : G_deriv H 4 2 = 0 := by simp [G_deriv]
    have h3 : G_deriv H 4 3 = 0 := by simp [G_deriv]
    have h4 : G_deriv H 4 4 = (6 : K) • CyclicGradRing.uGen := by simp [G_deriv]
    rw [h0, h1, h2, h3, h4]
    simp only [mul_zero, smul_zero, zero_add, G_hom_last, Z_hom_last, mul_smul_comm, smul_smul, ← sq]
    have hw4 : wt5 (4 : Fin 5) = 2 := by decide
    rw [hw4]
    norm_num

end WeightedRingProof

section SmoothThreefoldProof

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

private theorem irrelevant_le_of_X_and_u_gen {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K}
    (hH : H.IsHomogeneous 6) (I : Ideal (CyclicGradRing K H))
    (hX : ∀ k : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X k) ∈ I)
    (hu : CyclicGradRing.uGen ∈ I) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).toIdeal ≤ I := by
  classical
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hbase : ∀ {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous d →
      CyclicGradRing.ofBase (H := H) p ∈ I := by
    intro d hd p hp
    rw [p.as_sum, map_sum]
    refine Ideal.sum_mem I fun m hm => ?_
    have hm_deg := hp (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_deg
    have hne : m ≠ 0 := fun h0 => by rw [h0] at hm_deg; simp at hm_deg; omega
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, m j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
    have hadd : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
      ext l; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte]; omega
      · simp only [hjl, ↓reduceIte, tsub_zero, add_zero]
    have hsplit : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single j 1) (p.coeff m) * MvPolynomial.X j := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hadd]
    rw [hsplit, map_mul]
    exact Ideal.mul_mem_left I _ (hX j)
  intro x hx
  have h0 : (DirectSum.decompose (CyclicGradRing.grade K H) x 0 : CyclicGradRing K H) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff (CyclicGradRing.grade K H) x).mp hx
    simpa [GradedRing.proj_apply] using this
  have hx_sum : x = ∑ d ∈ (DirectSum.decompose (CyclicGradRing.grade K H) x).support,
      (DirectSum.decompose (CyclicGradRing.grade K H) x d : CyclicGradRing K H) :=
    (DirectSum.sum_support_decompose (CyclicGradRing.grade K H) x).symm
  rw [hx_sum]
  refine Ideal.sum_mem I fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext h0)
  let y : CyclicGradRing K H := (DirectSum.decompose (CyclicGradRing.grade K H) x d : CyclicGradRing K H)
  have hy_mem : y ∈ CyclicGradRing.grade K H d := (DirectSum.decompose (CyclicGradRing.grade K H) x d).2
  have hy_decomp : y = CyclicGradRing.ofBase y.p0 +
      CyclicGradRing.ofBase y.p1 * CyclicGradRing.uGen +
      CyclicGradRing.ofBase y.p2 * CyclicGradRing.uGen ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  change y ∈ I
  rw [hy_decomp]
  exact Ideal.add_mem I
    (Ideal.add_mem I (hbase hd_pos y.p0 hy_mem.1) (Ideal.mul_mem_left I _ hu))
    (Ideal.mul_mem_left I _ (by rw [pow_two]; exact Ideal.mul_mem_left I _ hu))

/-- The canonical 16-open smooth affine cover `cov16` of `T_H`:
`U_{i, k} = D_+(G_i · x_k)` for `(i, k) ∈ Fin 5 × Fin 4` with `i ≠ k`. -/
def cov16 (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    FinAffineCover (THScheme hH) where
  m := 16
  open_ α :=
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H (idxI α) * Z_hom H (idxK α).castSucc)
  isAffine α := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    exact Proj.isAffineOpen_basicOpen (CyclicGradRing.grade K H) _ (gk_mem hH (idxI α) (idxK α))
      (gkDeg_pos (idxI α))
  covers := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    -- First find `k : Fin 4` with `x_k ∉ x`:
    have hexK : ∃ k : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X k) ∉ x.asHomogeneousIdeal.toIdeal := by
      by_contra hall; push Not at hall
      have hu3 : CyclicGradRing.uGen ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [CyclicGradRing.uGen_cube]
        have hHmem : CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal := by
          have := congrArg (CyclicGradRing.ofBase (H := H)) (mv_euler hH)
          rw [map_sum] at this
          have h6m : (6 : K) • CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal := by
            have hsum_mem : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j * MvPolynomial.pderiv j H) ∈
                x.asHomogeneousIdeal.toIdeal :=
              Ideal.sum_mem _ fun j _ => by rw [map_mul]; exact Ideal.mul_mem_right _ _ (hall j)
            rw [Nat.cast_ofNat] at this
            have h6eq : CyclicGradRing.ofBase (H := H) ((6 : K) • H) = (6 : K) • CyclicGradRing.ofBase H := by
              apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]
            rw [← h6eq, ← this]; exact hsum_mem
          have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
            (algebraMap K (CyclicGradRing K H) h6.unit⁻¹.1) h6m
          rwa [← Algebra.smul_def, smul_smul, h6.val_inv_mul, one_smul] at hsm
        exact neg_mem hHmem
      have hu : CyclicGradRing.uGen ∈ x.asHomogeneousIdeal.toIdeal := x.isPrime.mem_of_pow_mem 3 hu3
      exact x.not_irrelevant_le (irrelevant_le_of_X_and_u_gen hH _ hall hu)
    obtain ⟨k, hk⟩ := hexK
    -- Next find `i : Fin 5` with `i ≠ k` and `G_i ∉ x`:
    have hexI : ∃ i : Fin 5, i.val ≠ k.val ∧ G_hom H i ∉ x.asHomogeneousIdeal.toIdeal := by
      by_contra hall; push Not at hall
      -- First deduce `G_k ∈ x` from Euler `∑_s w_s z_s G_s = 0` and `x_k ∉ x`:
      have hGk : G_hom H k.castSucc ∈ x.asHomogeneousIdeal.toIdeal := by
        have heul := euler_G_hom hH
        have hsplit : Z_hom H k.castSucc * G_hom H k.castSucc =
            -(∑ s ∈ Finset.univ.erase k.castSucc, ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s)) := by
          have hsum := Finset.add_sum_erase Finset.univ
            (fun s : Fin 5 => ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s)) (Finset.mem_univ k.castSucc)
          have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
          rw [hwk, Nat.cast_one, one_smul] at hsum
          rw [heul] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
        have hmem_prod : Z_hom H k.castSucc * G_hom H k.castSucc ∈ x.asHomogeneousIdeal.toIdeal := by
          rw [hsplit]
          refine neg_mem (Ideal.sum_mem _ fun s hs => ?_)
          have hne : s.val ≠ k.val := fun heq => (Finset.ne_of_mem_erase hs) (Fin.ext heq)
          have hGs : G_hom H s ∈ x.asHomogeneousIdeal.toIdeal := hall s hne
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hGs)
        rcases x.isPrime.mem_or_mem hmem_prod with hzk | hgk
        · rw [Z_hom_castSucc] at hzk; exact (hk hzk).elim
        · exact hgk
      -- So ALL FIVE `G_0, ..., G_4 ∈ x`!
      have hGall : ∀ i : Fin 5, G_hom H i ∈ x.asHomogeneousIdeal.toIdeal := fun i =>
        if h : i.val = k.val then (show i = k.castSucc from Fin.ext h) ▸ hGk else hall i h
      -- From `G_4 = 3 u^2 ∈ x`, get `u ∈ x`:
      have h3 : IsUnit (3 : K) :=
        isUnit_of_mul_isUnit_right (show IsUnit ((2 : K) * 3) by rw [show (2 : K) * 3 = 6 by ring]; exact h6)
      have hu : CyclicGradRing.uGen ∈ x.asHomogeneousIdeal.toIdeal := by
        have h4 : (3 : K) • CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := hGall 4
        have hu2 : CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
          have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
            (algebraMap K (CyclicGradRing K H) h3.unit⁻¹.1) h4
          rwa [← Algebra.smul_def, smul_smul, h3.val_inv_mul, one_smul] at hsm
        exact x.isPrime.mem_of_pow_mem 2 hu2
      -- From `hSmooth`, get `ofBase (X j) ∈ x` for all `j : Fin 4` (contradicting `hk`!):
      obtain ⟨N, hN⟩ := hSmooth k
      have hXK_pow : (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) ^ N ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← map_pow]
        have hmap : Ideal.map (CyclicGradRing.ofBase (H := H))
            (Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) ≤
            x.asHomogeneousIdeal.toIdeal := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          have := hGall j.castSucc
          rwa [G_hom_castSucc] at this
        exact hmap (Ideal.mem_map_of_mem _ hN)
      exact hk (x.isPrime.mem_of_pow_mem N hXK_pow)
    obtain ⟨i, hne, hi⟩ := hexI
    refine ⟨idx16Equiv.symm ⟨(i, k), hne⟩, ?_⟩
    have hI : idxI (idx16Equiv.symm ⟨(i, k), hne⟩) = i := by
      simp [idxI]
    have hK : idxK (idx16Equiv.symm ⟨(i, k), hne⟩) = k := by
      simp [idxK]
    rw [hI, hK, Proj.mem_basicOpen]
    intro hmem
    rcases x.isPrime.mem_or_mem hmem with h1 | h2
    · exact hi h1
    · rw [Z_hom_castSucc] at h2; exact hk h2

lemma awayToSec_res {f : CyclicGradRing K H} {U V : (THScheme hH).Opens}
    (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f) :
    secRes (sTH hH) hVU (awayToSec hH hU x) = awayToSec hH (hVU.trans hU) x := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  change ((Proj.awayToSection (CyclicGradRing.grade K H) f ≫
      (THScheme hH).presheaf.map (homOfLE hU).op) ≫
      (THScheme hH).presheaf.map (homOfLE hVU).op).hom x = _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

lemma awayToSec_awayMap {f g y : CyclicGradRing K H} {dg : ℕ}
    (hg : g ∈ CyclicGradRing.grade K H dg) (_hg_pos : 0 < dg) (hy : y = f * g)
    {U : (THScheme hH).Opens}
    (hUy : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) y)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f) :
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hUy (HomogeneousLocalization.awayMap (CyclicGradRing.grade K H) hg hy x) =
      awayToSec hH (hUy.trans (Proj.basicOpen_mono (CyclicGradRing.grade K H) f y ⟨g, hy⟩)) x := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  change ((CommRingCat.ofHom (HomogeneousLocalization.awayMap (CyclicGradRing.grade K H) hg hy) ≫
      Proj.awayToSection (CyclicGradRing.grade K H) y) ≫
      (THScheme hH).presheaf.map (homOfLE hUy).op).hom x = _
  rw [Proj.awayMap_awayToSection (CyclicGradRing.grade K H) hg hy, Category.assoc,
    ← Functor.map_comp]
  rfl

lemma awayToSec_fromZero {f : CyclicGradRing K H} {df : ℕ}
    (hf : f ∈ CyclicGradRing.grade K H df) (hdf : 0 < df)
    {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f)
    (c : K) :
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hU (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers f) (gradZeroEquiv hH c)) = algebraMap K (Sec (sTH hH) U) c := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  -- Use `Proj.awayι_toSpecZero` + `Proj.basicOpenToSpec_app_top` on `D_+(f)`, then restrict to `U`:
  have htop : (Proj.awayToSection (CyclicGradRing.grade K H) f).hom
      (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H) (Submonoid.powers f)
        (gradZeroEquiv hH c)) =
      algebraMap K (Sec (sTH hH) (Proj.basicOpen (CyclicGradRing.grade K H) f)) c := by
    let 𝒜 := CyclicGradRing.grade K H
    have hcomp : Proj.awayι 𝒜 f hf hdf ≫ sTH hH =
        Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
          (gradZeroEquiv hH).toRingHom)) := by
      rw [sTH, Proj.awayι_toSpecZero_assoc 𝒜 f hf hdf, ← Spec.map_comp]
      rfl
    have happ := congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ φ.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom) hcomp
    have hRHS : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
          (gradZeroEquiv hH).toRingHom))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom =
        CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
          (gradZeroEquiv hH).toRingHom) := by
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hRHS] at happ
    have hLHS : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Proj.awayι 𝒜 f hf hdf ≫ sTH hH).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
        Proj.awayToSection 𝒜 f =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          (sTH hH).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top (sTH hH) (Proj.basicOpen 𝒜 f)) := by
      have hspec := Proj.basicOpenToSpec_app_top 𝒜 f
      have hiso : (Proj.basicOpenIsoSpec 𝒜 f hf hdf).inv.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
          Proj.awayToSection 𝒜 f = (Proj.basicOpen 𝒜 f).topIso.hom := by
        rw [← cancel_mono (Proj.basicOpen 𝒜 f).topIso.inv, Category.assoc, Category.assoc,
          Iso.hom_inv_id]
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
            Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv =
            (Proj.basicOpenIsoSpec 𝒜 f hf hdf).hom.appTop := by
          rw [Proj.basicOpenIsoSpec_hom, ← Proj.basicOpenToSpec_app_top 𝒜 f]
        rw [h1, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
        simp
      have hι : ((Proj.basicOpen 𝒜 f).ι ≫ sTH hH).appTop =
          (sTH hH).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top (sTH hH) (Proj.basicOpen 𝒜 f)) ≫
            (Proj.basicOpen 𝒜 f).topIso.inv := by
        rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop, Scheme.Hom.appLE, Category.assoc]
        change (sTH hH).app ⊤ ≫ _ = (sTH hH).app ⊤ ≫ _
        congr 1
      rw [Proj.awayι, Category.assoc, Scheme.Hom.comp_appTop, Category.assoc,
        hiso, hι, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hfin := congrArg (fun g => (g ≫ Proj.awayToSection 𝒜 f).hom c) happ
    rw [Category.assoc, Category.assoc, hLHS] at hfin
    exact hfin.symm
  have hres := congrArg (secRes (sTH hH) hU) htop
  rw [AlgHom.commutes] at hres
  exact hres

lemma awayToSec_surjective {f : CyclicGradRing K H} {df : ℕ}
    (hf : f ∈ CyclicGradRing.grade K H df) (hdf : 0 < df) :
    letI := CyclicGradRing.gradedRing hH
    Function.Surjective (awayToSec hH (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f))) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  intro y
  let iso := Proj.basicOpenIsoAway (CyclicGradRing.grade K H) f hf hdf
  refine ⟨iso.inv.hom y, ?_⟩
  have h1 : Proj.awayToSection (CyclicGradRing.grade K H) f ≫
      (THScheme hH).presheaf.map (homOfLE (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f))).op =
      iso.hom := by
    have hid : (homOfLE (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f))).op = 𝟙 _ := rfl
    rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  change (Proj.awayToSection (CyclicGradRing.grade K H) f ≫
      (THScheme hH).presheaf.map (homOfLE (le_refl _)).op).hom (iso.inv.hom y) = y
  rw [h1]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom iso.inv_hom_id) y

lemma secOf_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    secRes (sTH hH) hVU (secOf hH k hU f hf) = secOf hH k (hVU.trans hU) f hf :=
  awayToSec_res hH hVU hU _

lemma secOf_zero (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (d : ℕ) :
    secOf hH k hU (d := d) (0 : CyclicGradRing K H) (zero_mem (CyclicGradRing.grade K H d)) = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf
  have hz : HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (Z_hom_mem_one H k) d 0 (by rw [smul_eq_mul, mul_one]; exact zero_mem _) = 0 := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_zero, Localization.mk_zero]
  rw [hz, map_zero]

lemma secOf_one (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secOf hH k hU (1 : CyclicGradRing K H) (letI := CyclicGradRing.gradedRing hH; SetLike.one_mem_graded _) = 1 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf
  have h1 : HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (Z_hom_mem_one H k) 0 1 (by rw [smul_eq_mul, mul_one]; exact SetLike.one_mem_graded _) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]
  rw [h1, map_one]

lemma secOf_add (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d) (hg : g ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (f + g) (add_mem hf hg) = secOf hH k hU f hf + secOf hH k hU g hg := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf; rw [← map_add]; congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk, Localization.add_mk_self]

lemma secOf_mul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d₁ d₂ : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d₁) (hg : g ∈ CyclicGradRing.grade K H d₂) :
    secOf hH k hU (f * g) (letI := CyclicGradRing.gradedRing hH; SetLike.mul_mem_graded hf hg) =
      secOf hH k hU f hf * secOf hH k hU g hg := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf; rw [← map_mul]; congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk, Localization.mk_mul]
  congr 1; apply Subtype.ext; simp [pow_add]

lemma secOf_pow (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) (n : ℕ) :
    secOf hH k hU (f ^ n) (letI := CyclicGradRing.gradedRing hH; SetLike.pow_mem_graded n hf) =
      (secOf hH k hU f hf) ^ n := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf; rw [← map_pow]; congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk, Localization.mk_pow]
  congr 1; apply Subtype.ext; simp [pow_mul, mul_comm]

lemma secOf_smul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (c : K) {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (c • f) ((CyclicGradRing.grade K H d).smul_mem c hf) =
      c • secOf hH k hU f hf := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  conv_rhs => rw [Algebra.smul_def, ← awayToSec_fromZero hH (Z_hom_mem_one H k) Nat.zero_lt_one hU c]
  unfold secOf; rw [← map_mul]; congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul]
  have hfz : (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers (Z_hom H k.castSucc)) (gradZeroEquiv hH c)).val =
      Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C c)) 1 := rfl
  rw [hfz]
  simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
    Localization.mk_mul, one_mul]
  congr 1
  rw [Algebra.smul_def]; rfl

lemma secOf_congr (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f g : CyclicGradRing K H} (hfg : f = g)
    (hf : f ∈ CyclicGradRing.grade K H d) (hg : g ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU f hf = secOf hH k hU g hg := by
  subst hfg; rfl

lemma secOf_congr_deg (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {f g : CyclicGradRing K H} (hfg : f = g)
    (hf : f ∈ CyclicGradRing.grade K H d₁) (hg : g ∈ CyclicGradRing.grade K H d₂) :
    secOf hH k hU f hf = secOf hH k hU g hg := by
  subst hd; subst hfg; rfl

lemma secOf_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : ι → CyclicGradRing K H) (hf : ∀ a, f a ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (∑ a ∈ s, f a) (sum_mem fun a _ => hf a) = ∑ a ∈ s, secOf hH k hU (f a) (hf a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change secOf hH k hU (∑ a ∈ ∅, f a) (sum_mem fun a _ => hf a) = 0
    exact (secOf_congr hH k hU Finset.sum_empty _ (zero_mem _)).trans (secOf_zero hH k hU d)
  | insert a s ha ih =>
    have hsum : ∑ b ∈ insert a s, f b = f a + ∑ b ∈ s, f b := Finset.sum_insert ha
    have heq : secOf hH k hU (∑ b ∈ insert a s, f b) (sum_mem fun b _ => hf b) =
        secOf hH k hU (f a + ∑ b ∈ s, f b) (add_mem (hf a) (sum_mem fun b _ => hf b)) :=
      secOf_congr hH k hU hsum _ _
    rw [heq, secOf_add hH k hU (hf a) (sum_mem fun b _ => hf b), ih, Finset.sum_insert ha]

lemma secOf_sum_mem {ι : Type*} (s : Finset ι) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : ι → CyclicGradRing K H) (hf : ∀ a ∈ s, f a ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (∑ a ∈ s, f a) (sum_mem hf) =
      ∑ a ∈ s.attach, secOf hH k hU (f a.1) (hf a.1 a.2) := by
  classical
  have hf' : ∀ a : s, f a.1 ∈ CyclicGradRing.grade K H d := fun a => hf a.1 a.2
  have hsum : ∑ a ∈ s, f a = ∑ a ∈ s.attach, f a.1 := (Finset.sum_attach s f).symm
  have hmem : (∑ a ∈ s.attach, f a.1) ∈ CyclicGradRing.grade K H d := sum_mem fun a _ => hf' a
  have h1 : secOf hH k hU (∑ a ∈ s, f a) (sum_mem hf) =
      secOf hH k hU (∑ a ∈ s.attach, f a.1) hmem := secOf_congr hH k hU hsum _ _
  rw [h1]
  exact secOf_sum hH s.attach k hU (fun a : s => f a.1) hf'

lemma secOf_Z_self (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secOf hH k hU (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc) = 1 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf
  have h1 : HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (Z_hom_mem_one H k) (wt5 k.castSucc) (Z_hom H k.castSucc)
      (by rw [smul_eq_mul, mul_one]; exact Z_hom_mem H k.castSucc) = 1 := by
    apply HomogeneousLocalization.val_injective
    have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_one]
    rw [← Localization.mk_self (1 : Submonoid.powers (Z_hom H k.castSucc))]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
      ⟨(1 : Submonoid.powers (Z_hom H k.castSucc)), ?_⟩)
    simp [hwk]
  rw [h1, map_one]

/-- **(P6) Chart-change law for `secOf`:** on `U ≤ D_+(x_k) ⊓ D_+(x_l)`,
`secOf l hUl f = (secOf l hUl (Z_hom k))^d * secOf k hUk f`. -/
theorem secOf_chart_change (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H l.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    secOf hH l hUl f hf =
      (secOf hH l hUl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ d * secOf hH k hUk f hf := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
  have hZk : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
  have hZl : Z_hom H l.castSucc ∈ 𝒜 1 := Z_hom_mem_one H l
  have hUkl : U ≤ Proj.basicOpen 𝒜 (Z_hom H k.castSucc * Z_hom H l.castSucc) := by
    intro x hx
    rw [Proj.mem_basicOpen]
    intro hmem
    rcases x.isPrime.mem_or_mem hmem with h1 | h2
    · exact (Proj.mem_basicOpen 𝒜 _ x).mp (hUk hx) h1
    · exact (Proj.mem_basicOpen 𝒜 _ x).mp (hUl hx) h2
  unfold secOf
  rw [← awayToSec_awayMap hH hZk Nat.zero_lt_one (mul_comm _ _) hUkl,
      ← awayToSec_awayMap hH hZk Nat.zero_lt_one (mul_comm _ _) hUkl,
      ← awayToSec_awayMap hH hZl Nat.zero_lt_one rfl hUkl,
      ← map_pow, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
    HomogeneousLocalization.Away.mk]
  rw [HomogeneousLocalization.val_awayMap_mk 𝒜 hZk (mul_comm _ _) (d • 1) ⟨f, by simpa using hf⟩ d (SetLike.pow_mem_graded d hZl),
      HomogeneousLocalization.val_awayMap_mk 𝒜 hZk (mul_comm _ _) (wt5 k.castSucc • 1) ⟨Z_hom H k.castSucc, by simpa using Z_hom_mem H k.castSucc⟩ (wt5 k.castSucc) (SetLike.pow_mem_graded _ hZl),
      HomogeneousLocalization.val_awayMap_mk 𝒜 hZl rfl (d • 1) ⟨f, by simpa using hf⟩ d (SetLike.pow_mem_graded d hZk)]
  rw [Localization.mk_pow, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
    ⟨(1 : Submonoid.powers (Z_hom H k.castSucc * Z_hom H l.castSucc)), ?_⟩)
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul, hwk, pow_one]
  ring

lemma zSec_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (s : Fin 5) :
    secRes (sTH hH) hVU (zSec hH k hU s) = zSec hH k (hVU.trans hU) s :=
  secOf_res hH k hVU hU _ _

lemma zSec_self (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    zSec hH k hU k.castSucc = 1 :=
  secOf_Z_self hH k hU

/-- Dehomogenization of a homogeneous polynomial `p ∈ K[x₀..x₃]` equals `aeval (z_0, …, z_3) p`! -/
theorem secOf_ofBase_eq_aeval (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    secOf hH k hU (CyclicGradRing.ofBase p)
      ⟨hp, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩ =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) p := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hdeg_m : ∀ m : Fin 4 →₀ ℕ, Finsupp.degree m = m 0 + m 1 + m 2 + m 3 := fun m => by
    change ∑ i ∈ m.support, m i = m 0 + m 1 + m 2 + m 3
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_four]
  have hmem_ofBase : ∀ {m : ℕ} (q : MvPolynomial (Fin 4) K), q.IsHomogeneous m →
      CyclicGradRing.ofBase (H := H) q ∈ CyclicGradRing.grade K H m := fun q hq =>
    ⟨hq, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : K) (hm : m 0 + m 1 + m 2 + m 3 = d),
      secOf hH k hU (CyclicGradRing.ofBase (MvPolynomial.monomial m c))
        (hmem_ofBase _ (show (MvPolynomial.monomial m c).IsHomogeneous d from
          MvPolynomial.isHomogeneous_monomial (n := d) c (by rw [hdeg_m]; exact hm))) =
        MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) (MvPolynomial.monomial m c) := by
    intro m c hm
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    have hprod_hom : CyclicGradRing.ofBase (H := H) (MvPolynomial.monomial m c) =
        c • (((Z_hom H 0) ^ (m 0) * (Z_hom H 1) ^ (m 1)) * ((Z_hom H 2) ^ (m 2) * (Z_hom H 3) ^ (m 3))) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
        map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      rw [Algebra.smul_def]
      change CyclicGradRing.ofBase (MvPolynomial.C c) * _ = CyclicGradRing.ofBase (MvPolynomial.C c) * _
      simp only [Z_hom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      ring
    have hm_deg : m 0 + m 1 + (m 2 + m 3) = d := by omega
    have h0 : Z_hom H 0 ^ m 0 ∈ CyclicGradRing.grade K H (m 0) := by
      simpa using SetLike.pow_mem_graded (m 0) (Z_hom_mem_one H 0)
    have h1 : Z_hom H 1 ^ m 1 ∈ CyclicGradRing.grade K H (m 1) := by
      simpa using SetLike.pow_mem_graded (m 1) (Z_hom_mem_one H 1)
    have h2 : Z_hom H 2 ^ m 2 ∈ CyclicGradRing.grade K H (m 2) := by
      simpa using SetLike.pow_mem_graded (m 2) (Z_hom_mem_one H 2)
    have h3 : Z_hom H 3 ^ m 3 ∈ CyclicGradRing.grade K H (m 3) := by
      simpa using SetLike.pow_mem_graded (m 3) (Z_hom_mem_one H 3)
    have hprod_mem : ((Z_hom H 0) ^ (m 0) * (Z_hom H 1) ^ (m 1)) *
        ((Z_hom H 2) ^ (m 2) * (Z_hom H 3) ^ (m 3)) ∈ CyclicGradRing.grade K H d := by
      rw [← hm_deg]
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (SetLike.mul_mem_graded h2 h3)
    have hcongr1 := secOf_congr hH k hU hprod_hom
      (hmem_ofBase _ (show (MvPolynomial.monomial m c).IsHomogeneous d from
        MvPolynomial.isHomogeneous_monomial (n := d) c (by rw [hdeg_m]; exact hm)))
      ((CyclicGradRing.grade K H d).smul_mem c hprod_mem)
    rw [hcongr1, secOf_smul hH k hU c hprod_mem]
    have hsplit : secOf hH k hU (((Z_hom H 0) ^ (m 0) * (Z_hom H 1) ^ (m 1)) *
        ((Z_hom H 2) ^ (m 2) * (Z_hom H 3) ^ (m 3))) hprod_mem =
        (zSec hH k hU 0) ^ (m 0) * (zSec hH k hU 1) ^ (m 1) *
        (zSec hH k hU 2) ^ (m 2) * (zSec hH k hU 3) ^ (m 3) := by
      subst hm_deg
      rw [secOf_mul hH k hU (SetLike.mul_mem_graded h0 h1) (SetLike.mul_mem_graded h2 h3),
        secOf_mul hH k hU h0 h1, secOf_mul hH k hU h2 h3,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h0 (SetLike.pow_mem_graded (m 0) (Z_hom_mem H 0)), secOf_pow,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h1 (SetLike.pow_mem_graded (m 1) (Z_hom_mem H 1)), secOf_pow,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h2 (SetLike.pow_mem_graded (m 2) (Z_hom_mem H 2)), secOf_pow,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h3 (SetLike.pow_mem_graded (m 3) (Z_hom_mem H 3)), secOf_pow]
      change ((zSec hH k hU 0) ^ (m 0) * (zSec hH k hU 1) ^ (m 1)) *
        ((zSec hH k hU 2) ^ (m 2) * (zSec hH k hU 3) ^ (m 3)) = _
      ring
    rw [hsplit, Algebra.smul_def]
    change (algebraMap K (Sec (sTH hH) U)) c *
        (zSec hH k hU (Fin.castSucc 0) ^ m 0 * zSec hH k hU (Fin.castSucc 1) ^ m 1 *
          zSec hH k hU (Fin.castSucc 2) ^ m 2 * zSec hH k hU (Fin.castSucc 3) ^ m 3) = _
    rfl
  have hp_sum : CyclicGradRing.ofBase (H := H) p =
      ∑ m ∈ p.support, CyclicGradRing.ofBase (MvPolynomial.monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum _ _ _
  have hm_deg_all : ∀ m ∈ p.support, m 0 + m 1 + m 2 + m 3 = d := fun m hm => by
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hdeg
  have hmem_all : ∀ m ∈ p.support, CyclicGradRing.ofBase (H := H) (MvPolynomial.monomial m (p.coeff m)) ∈
      CyclicGradRing.grade K H d := fun m hm =>
    hmem_ofBase _ (show (MvPolynomial.monomial m (p.coeff m)).IsHomogeneous d from
      MvPolynomial.isHomogeneous_monomial (n := d) (p.coeff m) (by rw [hdeg_m]; exact hm_deg_all m hm))
  trans secOf hH k hU (∑ m ∈ p.support, CyclicGradRing.ofBase (MvPolynomial.monomial m (p.coeff m))) (sum_mem hmem_all)
  · exact secOf_congr hH k hU hp_sum _ (sum_mem hmem_all)
  rw [secOf_sum_mem hH p.support k hU _ hmem_all]
  conv_rhs => rw [p.as_sum, map_sum, ← Finset.sum_attach p.support]
  exact Finset.sum_congr rfl fun m _ => hmon m.1 (p.coeff m.1) (hm_deg_all m.1 m.2)

lemma GSec_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    secRes (sTH hH) hVU (GSec hH k hU i) = GSec hH k (hVU.trans hU) i :=
  secOf_res hH k hVU hU _ _

lemma GSec_castSucc (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4) :
    GSec hH k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j H) := by
  have h1 := secOf_ofBase_eq_aeval hH k hU (MvPolynomial.pderiv j H) (mv_pderiv_isHomogeneous hH j)
  have h2 : G_hom H j.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv j H) := G_hom_castSucc H j
  have hdeg : 6 - wt5 j.castSucc = 5 := by fin_cases j <;> decide
  rw [← h1]
  unfold GSec
  exact secOf_congr_deg hH k hU hdeg h2 _ _

lemma GSec_last (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    GSec hH k hU 4 = (3 : K) • (zSec hH k hU 4) ^ 2 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold GSec zSec
  have hdeg : 6 - wt5 (4 : Fin 5) = 2 • wt5 (4 : Fin 5) := by decide
  have hG4 : G_hom H 4 = (3 : K) • (Z_hom H 4) ^ 2 := by rw [G_hom_last, Z_hom_last]
  have hpow_mem : (Z_hom H 4) ^ 2 ∈ CyclicGradRing.grade K H (2 • wt5 (4 : Fin 5)) :=
    SetLike.pow_mem_graded 2 (Z_hom_mem H 4)
  have h3_mem : (3 : K) • (Z_hom H 4) ^ 2 ∈ CyclicGradRing.grade K H (2 • wt5 (4 : Fin 5)) :=
    (CyclicGradRing.grade K H _).smul_mem (3 : K) hpow_mem
  rw [secOf_congr_deg hH k hU hdeg hG4 (G_hom_mem hH 4) h3_mem,
    secOf_smul hH k hU (3 : K) hpow_mem, secOf_pow hH k hU (Z_hom_mem H 4) 2]

/-- Local weighted Euler identity `∑_s w_s z_s G_s = 0` on `U ≤ D_+(x_k)`. -/
theorem euler_GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * GSec hH k hU s = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hprod_mem : ∀ s : Fin 5, Z_hom H s * G_hom H s ∈ CyclicGradRing.grade K H 6 := fun s => by
    have h1 := SetLike.mul_mem_graded (Z_hom_mem H s) (G_hom_mem hH s)
    have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
    rwa [hsum] at h1
  have hmem : ∀ s : Fin 5,
      ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s) ∈ CyclicGradRing.grade K H 6 := fun s =>
    (CyclicGradRing.grade K H 6).smul_mem _ (hprod_mem s)
  have h0 := secOf_congr hH k hU (euler_G_hom hH) (sum_mem fun s _ => hmem s) (zero_mem _)
  rw [secOf_zero, secOf_sum (hf := hmem)] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [secOf_smul hH k hU ((wt5 s : ℕ) : K) (hprod_mem s)]
  have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
  have hmul : secOf hH k hU (Z_hom H s * G_hom H s) (hprod_mem s) =
      zSec hH k hU s * GSec hH k hU s :=
    (secOf_congr_deg hH k hU hsum.symm rfl (hprod_mem s)
      (SetLike.mul_mem_graded (Z_hom_mem H s) (G_hom_mem hH s))).trans
      (secOf_mul hH k hU (Z_hom_mem H s) (G_hom_mem hH s))
  rw [hmul, Algebra.smul_def, map_natCast, mul_assoc]

/-- Local hypersurface relation `z₄³ + H(z₀, z₁, z₂, z₃) = 0` on `U ≤ D_+(x_k)`. -/
theorem hypersurf_zSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    (zSec hH k hU 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) H = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rw [← secOf_ofBase_eq_aeval hH k hU H hH]
  have hu3_mem : (Z_hom H 4) ^ 3 ∈ CyclicGradRing.grade K H 6 := by
    have := SetLike.pow_mem_graded 3 (Z_hom_mem H 4)
    simpa [wt5] using this
  have hH_mem : CyclicGradRing.ofBase (H := H) H ∈ CyclicGradRing.grade K H 6 :=
    ⟨hH, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  have hpow : (zSec hH k hU 4) ^ 3 = secOf hH k hU ((Z_hom H 4) ^ 3) hu3_mem :=
    (secOf_pow hH k hU (Z_hom_mem H 4) 3).symm.trans (secOf_congr_deg hH k hU (by decide) rfl _ hu3_mem)
  have hH_eq : secOf hH k hU (CyclicGradRing.ofBase H)
      ⟨hH, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩ =
      secOf hH k hU (CyclicGradRing.ofBase H) hH_mem := rfl
  rw [hpow, hH_eq, ← secOf_add hH k hU hu3_mem hH_mem]
  have hzero : (Z_hom H 4) ^ 3 + CyclicGradRing.ofBase H = 0 := by
    rw [Z_hom_last, CyclicGradRing.uGen_cube, neg_add_cancel]
  exact (secOf_congr hH k hU hzero _ (zero_mem _)).trans (secOf_zero hH k hU 6)

/-- Fundamental differential relation `∑_s G_s • dz_s = 0` on `U ≤ D_+(x_k)`! -/
theorem sum_GSec_dzSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, GSec hH k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) = 0 := by
  have hD := congrArg (KaehlerDifferential.D K (Sec (sTH hH) U)) (hypersurf_zSec hH k hU)
  rw [map_add, map_zero, kaehler_D_pow, kaehler_D_aeval] at hD
  rw [Fin.sum_univ_five]
  have h4 : GSec hH k hU 4 • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 4) =
      (((3 : ℕ) : Sec (sTH hH) U) * (zSec hH k hU 4) ^ (3 - 1)) •
        KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 4) := by
    rw [GSec_last, Algebra.smul_def, map_ofNat]
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by decide]
  rw [Fin.sum_univ_four] at hD
  change GSec hH k hU (0 : Fin 4).castSucc • _ + GSec hH k hU (1 : Fin 4).castSucc • _ +
      GSec hH k hU (2 : Fin 4).castSucc • _ + GSec hH k hU (3 : Fin 4).castSucc • _ +
      GSec hH k hU 4 • _ = 0
  simp only [show (3 : ℕ) - 1 = 2 by decide] at hD h4
  simp only [GSec_castSucc, h4]
  have hD' :
      (((3 : ℕ) : Sec (sTH hH) U) * (zSec hH k hU 4) ^ 2) •
          KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 4) +
        (MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 0 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 0) +
          MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 1 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 1) +
          MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 2 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 2) +
          MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 3 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 3)) = 0 := hD
  rw [← hD']
  abel

theorem GSec_mul_GInvSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    GSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) i * GInvSec hH i k hU = 1 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  have hZk : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
  have hGi_pos : 0 < 6 - wt5 i := by have := wt5_le_two i; omega
  unfold GSec secOf GInvSec
  rw [← awayToSec_awayMap hH (G_hom_mem hH i) hGi_pos (mul_comm _ _) hU, ← map_mul]
  have h1 : HomogeneousLocalization.awayMap 𝒜 (G_hom_mem hH i) (mul_comm _ _)
      (HomogeneousLocalization.Away.mk 𝒜 hZk (6 - wt5 i) (G_hom H i) (by simpa using G_hom_mem hH i)) *
      HomogeneousLocalization.Away.mk 𝒜 (gk_mem hH i k) 1 ((Z_hom H k.castSucc) ^ gkDeg i)
        (by simpa using SetLike.pow_mem_graded (gkDeg i) hZk) = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_awayMap_mk 𝒜 (G_hom_mem hH i) (mul_comm _ _)
        ((6 - wt5 i) • 1) ⟨G_hom H i, by simpa using G_hom_mem hH i⟩ (6 - wt5 i) (SetLike.pow_mem_graded _ hZk),
      Localization.mk_mul, ← Localization.mk_self (1 : Submonoid.powers (G_hom H i * Z_hom H k.castSucc))]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
      ⟨(1 : Submonoid.powers (G_hom H i * Z_hom H k.castSucc)), ?_⟩)
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, gkDeg, mul_pow, pow_succ]
    ring
  rw [h1, map_one]

theorem GInvSec_mul_GSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    GInvSec hH i k hU * GSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) i = 1 := by
  rw [mul_comm]; exact GSec_mul_GInvSec hH i k hU

private lemma awayToSec_mk_eq_secOf_mul_GInvSec_pow (i : Fin 5) (k : Fin 4)
    {U : (THScheme hH).Opens}
    (hU_gk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (n : ℕ) (a : CyclicGradRing K H) (ha : a ∈ CyclicGradRing.grade K H (n • gkDeg i)) :
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hU_gk
        (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H) (gk_mem hH i k) n a ha) =
      secOf hH k (hU_gk.trans (basicOpen_gk_le_Z hH i k)) a (by simpa [smul_eq_mul] using ha) *
        (GInvSec hH i k hU_gk) ^ n := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  have hGi_pos : 0 < 6 - wt5 i := by have := wt5_le_two i; omega
  have hZk : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
  unfold secOf GInvSec
  rw [← awayToSec_awayMap hH (G_hom_mem hH i) hGi_pos (mul_comm _ _) hU_gk,
    ← map_pow, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_awayMap_mk 𝒜 (G_hom_mem hH i) (mul_comm _ _)
      ((n * gkDeg i) • 1) ⟨a, by simpa [smul_eq_mul] using ha⟩ (n * gkDeg i)
      (SetLike.pow_mem_graded _ hZk),
    Localization.mk_pow, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
    ⟨(1 : Submonoid.powers (G_hom H i * Z_hom H k.castSucc)), ?_⟩)
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    pow_one, mul_pow, ← pow_mul]
  have hmul_comm : gkDeg i * n = n * gkDeg i := mul_comm _ _
  rw [hmul_comm]
  ring

private lemma secOf_mem_adjoin_zSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU_Z : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (S : Set (Sec (sTH hH) U)) (hS : Set.range (zSec hH k hU_Z) ⊆ S)
    {d : ℕ} (a : CyclicGradRing K H) (ha_mem : a ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU_Z a ha_mem ∈ Algebra.adjoin K S := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  have haeval_mem : ∀ p : MvPolynomial (Fin 4) K,
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU_Z j.castSucc) p ∈ Algebra.adjoin K S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | mul_X u j hu =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hu (Algebra.subset_adjoin (hS ⟨j.castSucc, rfl⟩))
  have hu_mem : zSec hH k hU_Z 4 ∈ Algebra.adjoin K S :=
    Algebra.subset_adjoin (hS ⟨4, rfl⟩)
  have ha_decomp : a = CyclicGradRing.ofBase a.p0 +
      (CyclicGradRing.ofBase a.p1 * Z_hom H 4 + CyclicGradRing.ofBase a.p2 * (Z_hom H 4) ^ 2) := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, Z_hom_last, CyclicGradRing.uGen,
      pow_two, CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  have hp0_mem : CyclicGradRing.ofBase (H := H) a.p0 ∈ 𝒜 d :=
    ⟨ha_mem.1, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  have hp1_mem : CyclicGradRing.ofBase (H := H) a.p1 * Z_hom H 4 ∈ 𝒜 d := by
    have h1 := ha_mem.2.1
    by_cases h2 : 2 ≤ d
    · simp only [h2, ↓reduceIte] at h1
      have hmul := SetLike.mul_mem_graded
        (show CyclicGradRing.ofBase (H := H) a.p1 ∈ 𝒜 (d - 2) from
          ⟨h1, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
            by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
        (Z_hom_mem H 4)
      have heq : d - 2 + wt5 4 = d := by
        change d - 2 + 2 = d; omega
      rwa [heq] at hmul
    · simp only [h2, ↓reduceIte] at h1
      rw [h1, map_zero, zero_mul]; exact zero_mem _
  have hp2_mem : CyclicGradRing.ofBase (H := H) a.p2 * (Z_hom H 4) ^ 2 ∈ 𝒜 d := by
    have h2 := ha_mem.2.2
    by_cases h4 : 4 ≤ d
    · simp only [h4, ↓reduceIte] at h2
      have hmul := SetLike.mul_mem_graded
        (show CyclicGradRing.ofBase (H := H) a.p2 ∈ 𝒜 (d - 4) from
          ⟨h2, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
            by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
        (SetLike.pow_mem_graded 2 (Z_hom_mem H 4))
      have heq : d - 4 + 2 • wt5 4 = d := by
        change d - 4 + 4 = d; omega
      rwa [heq] at hmul
    · simp only [h4, ↓reduceIte] at h2
      rw [h2, map_zero, zero_mul]; exact zero_mem _
  rw [secOf_congr hH k hU_Z ha_decomp _ (add_mem hp0_mem (add_mem hp1_mem hp2_mem)),
    secOf_add hH k hU_Z hp0_mem (add_mem hp1_mem hp2_mem),
    secOf_add hH k hU_Z hp1_mem hp2_mem, secOf_ofBase_eq_aeval hH k hU_Z a.p0 ha_mem.1]
  refine add_mem (haeval_mem a.p0) (add_mem ?_ ?_)
  · have h1 := ha_mem.2.1
    by_cases h2 : 2 ≤ d
    · simp only [h2, ↓reduceIte] at h1
      have heq : d - 2 + wt5 4 = d := by
        change d - 2 + 2 = d; omega
      have hmul := secOf_mul hH k hU_Z
        (show CyclicGradRing.ofBase (H := H) a.p1 ∈ 𝒜 (d - 2) from
          ⟨h1, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
            by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
        (Z_hom_mem H 4)
      have hsec : secOf hH k hU_Z (CyclicGradRing.ofBase a.p1 * Z_hom H 4) hp1_mem =
          MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU_Z j.castSucc) a.p1 * zSec hH k hU_Z 4 := by
        rw [← secOf_ofBase_eq_aeval hH k hU_Z a.p1 h1]
        exact (secOf_congr_deg hH k hU_Z heq.symm rfl _ _).trans hmul
      rw [hsec]; exact mul_mem (haeval_mem a.p1) hu_mem
    · simp only [h2, ↓reduceIte] at h1
      have hz : CyclicGradRing.ofBase (H := H) a.p1 * Z_hom H 4 = 0 := by rw [h1, map_zero, zero_mul]
      rw [secOf_congr hH k hU_Z hz _ (zero_mem _), secOf_zero]; exact zero_mem _
  · have h2 := ha_mem.2.2
    by_cases h4 : 4 ≤ d
    · simp only [h4, ↓reduceIte] at h2
      have heq : d - 4 + 2 • wt5 4 = d := by
        change d - 4 + 4 = d; omega
      have hmul := secOf_mul hH k hU_Z
        (show CyclicGradRing.ofBase (H := H) a.p2 ∈ 𝒜 (d - 4) from
          ⟨h2, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
            by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
        (SetLike.pow_mem_graded 2 (Z_hom_mem H 4))
      have hsec : secOf hH k hU_Z (CyclicGradRing.ofBase a.p2 * (Z_hom H 4) ^ 2) hp2_mem =
          MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU_Z j.castSucc) a.p2 * (zSec hH k hU_Z 4) ^ 2 := by
        change _ = _ * (secOf hH k hU_Z (Z_hom H 4) (Z_hom_mem H 4)) ^ 2
        rw [← secOf_ofBase_eq_aeval hH k hU_Z a.p2 h2, ← secOf_pow (hf := Z_hom_mem H 4)]
        exact (secOf_congr_deg hH k hU_Z heq.symm rfl _ _).trans hmul
      rw [hsec]; exact mul_mem (haeval_mem a.p2) (pow_mem hu_mem 2)
    · simp only [h4, ↓reduceIte] at h2
      have hz : CyclicGradRing.ofBase (H := H) a.p2 * (Z_hom H 4) ^ 2 = 0 := by rw [h2, map_zero, zero_mul]
      rw [secOf_congr hH k hU_Z hz _ (zero_mem _), secOf_zero]; exact zero_mem _

private lemma adjoin_zSec_GInvSec_eq_top (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU_gk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hsurj : Function.Surjective (awayToSec hH hU_gk)) :
    Algebra.adjoin K (Set.range (zSec hH k (hU_gk.trans (basicOpen_gk_le_Z hH i k))) ∪
      {GInvSec hH i k hU_gk} : Set (Sec (sTH hH) U)) = ⊤ := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rw [eq_top_iff]
  intro y _
  obtain ⟨q, rfl⟩ := hsurj y
  obtain ⟨n, a, ha, rfl⟩ := q.mk_surjective _ (gk_mem hH i k)
  rw [awayToSec_mk_eq_secOf_mul_GInvSec_pow hH i k hU_gk n a ha]
  exact mul_mem
    (secOf_mem_adjoin_zSec hH k (hU_gk.trans (basicOpen_gk_le_Z hH i k)) _ Set.subset_union_left a _)
    (pow_mem (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))) n)

private lemma card_other_fin5 (i : Fin 5) (k : Fin 4) (hik : i ≠ k.castSucc) :
    Fintype.card { s : Fin 5 // s ≠ i ∧ s ≠ k.castSucc } = 3 :=
  (by decide : ∀ (a b : Fin 5), a ≠ b → Fintype.card { s : Fin 5 // s ≠ a ∧ s ≠ b } = 3)
    i k.castSucc hik

private noncomputable def e3Gen (i : Fin 5) (k : Fin 4) (hik : i ≠ k.castSucc)
    {U : (THScheme hH).Opens}
    (hU_Z : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    Fin 3 → KaehlerDifferential K (Sec (sTH hH) U) :=
  fun t => KaehlerDifferential.D K (Sec (sTH hH) U)
    (zSec hH k hU_Z ((Fintype.equivFinOfCardEq (card_other_fin5 i k hik)).symm t).1)

private lemma dzSec_mem_span_e3Gen (i : Fin 5) (k : Fin 4) (hik : i ≠ k.castSucc)
    {U : (THScheme hH).Opens}
    (hU_gk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (s : Fin 5) :
    KaehlerDifferential.D K (Sec (sTH hH) U)
      (zSec hH k (hU_gk.trans (basicOpen_gk_le_Z hH i k)) s) ∈
      Submodule.span (Sec (sTH hH) U)
        (Set.range (e3Gen hH i k hik (hU_gk.trans (basicOpen_gk_le_Z hH i k)))) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hU_Z : U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc) :=
    hU_gk.trans (basicOpen_gk_le_Z hH i k)
  have hother : ∀ r : Fin 5, r ≠ i →
      KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU_Z r) ∈
        Submodule.span (Sec (sTH hH) U) (Set.range (e3Gen hH i k hik hU_Z)) := by
    intro r hri
    by_cases hrk : r = k.castSucc
    · rw [hrk, zSec_self, Derivation.map_one_eq_zero]; exact zero_mem _
    · exact Submodule.subset_span ⟨Fintype.equivFinOfCardEq (card_other_fin5 i k hik) ⟨r, hri, hrk⟩, by
        simp [e3Gen]⟩
  by_cases hsi : s = i
  · rw [hsi]
    have hrel := sum_GSec_dzSec hH k hU_Z
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun r : Fin 5 => GSec hH k hU_Z r • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU_Z r))
      (Finset.mem_univ i)
    rw [hrel] at hsplit
    have hGiD : GSec hH k hU_Z i • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU_Z i) =
        -(∑ r ∈ Finset.univ.erase i,
            GSec hH k hU_Z r • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU_Z r)) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hDzi : KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU_Z i) =
        -(GInvSec hH i k hU_gk • ∑ r ∈ Finset.univ.erase i,
            GSec hH k hU_Z r • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU_Z r)) := by
      rw [← smul_neg, ← hGiD, smul_smul, GInvSec_mul_GSec hH i k hU_gk, one_smul]
    rw [hDzi]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr =>
      Submodule.smul_mem _ _ (hother r (Finset.ne_of_mem_erase hr))))
  · exact hother s hsi

private lemma dGInvSec_mem_span_e3Gen (i : Fin 5) (k : Fin 4) (hik : i ≠ k.castSucc)
    {U : (THScheme hH).Opens}
    (hU_gk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    KaehlerDifferential.D K (Sec (sTH hH) U) (GInvSec hH i k hU_gk) ∈
      Submodule.span (Sec (sTH hH) U)
        (Set.range (e3Gen hH i k hik (hU_gk.trans (basicOpen_gk_le_Z hH i k)))) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hU_Z : U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc) :=
    hU_gk.trans (basicOpen_gk_le_Z hH i k)
  have hprod := congrArg (KaehlerDifferential.D K (Sec (sTH hH) U)) (GSec_mul_GInvSec hH i k hU_gk)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hprod
  have hDgi : GSec hH k hU_Z i • KaehlerDifferential.D K (Sec (sTH hH) U) (GInvSec hH i k hU_gk) =
      -(GInvSec hH i k hU_gk • KaehlerDifferential.D K (Sec (sTH hH) U) (GSec hH k hU_Z i)) :=
    eq_neg_of_add_eq_zero_left hprod
  have hDGinv : KaehlerDifferential.D K (Sec (sTH hH) U) (GInvSec hH i k hU_gk) =
      -(GInvSec hH i k hU_gk ^ 2 • KaehlerDifferential.D K (Sec (sTH hH) U) (GSec hH k hU_Z i)) := by
    rw [pow_two, mul_smul, ← smul_neg, ← hDgi, smul_smul, GInvSec_mul_GSec hH i k hU_gk, one_smul]
  rw [hDGinv]
  refine neg_mem (Submodule.smul_mem _ _ ?_)
  by_cases hi4 : i.val < 4
  · have hi_eq : GSec hH k hU_Z i = GSec hH k hU_Z (⟨i.val, hi4⟩ : Fin 4).castSucc :=
      congrArg (GSec hH k hU_Z) (Fin.ext rfl)
    rw [hi_eq, GSec_castSucc, kaehler_D_aeval]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (dzSec_mem_span_e3Gen hH i k hik hU_gk j.castSucc)
  · have hi4' : GSec hH k hU_Z i = GSec hH k hU_Z 4 :=
      congrArg (GSec hH k hU_Z) (Fin.ext (by omega))
    rw [hi4', GSec_last, (KaehlerDifferential.D K (Sec (sTH hH) U)).map_smul, kaehler_D_pow]
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (dzSec_mem_span_e3Gen hH i k hik hU_gk 4))

private lemma deRhamSec_four_eq_zero_on_open (i : Fin 5) (k : Fin 4) (hik : i ≠ k.castSucc)
    {U : (THScheme hH).Opens}
    (hU_gk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hsurj : Function.Surjective (awayToSec hH hU_gk))
    (ω : deRhamSec (sTH hH) U 4) : ω = 0 := by
  have hgen_top := adjoin_zSec_GInvSec_eq_top hH i k hU_gk hsurj
  have hspan_top :
      Submodule.span (Sec (sTH hH) U)
        (Set.range (e3Gen hH i k hik (hU_gk.trans (basicOpen_gk_le_Z hH i k)))) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha_mem : a ∈ Algebra.adjoin K
        (Set.range (zSec hH k (hU_gk.trans (basicOpen_gk_le_Z hH i k))) ∪
          {GInvSec hH i k hU_gk} : Set (Sec (sTH hH) U)) := by
      rw [hgen_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha_mem
    · rintro x (⟨s, rfl⟩ | rfl)
      · exact dzSec_mem_span_e3Gen hH i k hik hU_gk s
      · exact dGInvSec_mem_span_e3Gen hH i k hik hU_gk
    · intro c; rw [Derivation.map_algebraMap]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y _ _ hx hy; rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  exact deRhamModule_four_eq_zero_of_three_gens
    (e3Gen hH i k hik (hU_gk.trans (basicOpen_gk_le_Z hH i k))) hspan_top ω

end SmoothThreefoldProof

private theorem chartsBundle_proof : ChartsBundle where
  kaehler_D_pow := @kaehler_D_pow.{0, 0}
  kaehler_D_aeval := @kaehler_D_aeval.{0, 0}
  euler_G_hom := @euler_G_hom
  euler_R_hom := @euler_R_hom
  G_deriv_symm := @G_deriv_symm
  euler_G_deriv := @euler_G_deriv
  cov16_covers := fun hH h6 hSmooth => (cov16 hH h6 hSmooth).covers
  awayToSec_res := @awayToSec_res
  awayToSec_awayMap := @awayToSec_awayMap
  awayToSec_fromZero := @awayToSec_fromZero
  awayToSec_surjective := @awayToSec_surjective
  secOf_res := @secOf_res
  secOf_zero := @secOf_zero
  secOf_one := @secOf_one
  secOf_add := @secOf_add
  secOf_mul := @secOf_mul
  secOf_pow := @secOf_pow
  secOf_smul := @secOf_smul
  secOf_Z_self := @secOf_Z_self
  secOf_chart_change := @secOf_chart_change
  secOf_ofBase_eq_aeval := @secOf_ofBase_eq_aeval
  GSec_castSucc := @GSec_castSucc
  GSec_last := @GSec_last
  euler_GSec := @euler_GSec
  hypersurf_zSec := @hypersurf_zSec
  sum_GSec_dzSec := @sum_GSec_dzSec
  GSec_mul_GInvSec := @GSec_mul_GInvSec
  deRhamSec_four_eq_zero_on_open := fun hH i k hik ω =>
    deRhamSec_four_eq_zero_on_open hH i k hik (le_refl _) (awayToSec_surjective hH (gk_mem hH i k) (gkDeg_pos i)) ω

end ChartsProof

end FptCechOmegaLift

theorem solution : FptCechOmegaLift.ChartsBundle :=
  FptCechOmegaLift.chartsBundle_proof
