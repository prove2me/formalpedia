-- Prove2me | solution 1 for F3SubsetSum.Supplement.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-09T03:14:27.378022+00:00
-- url     : https://prove2.me/submissions/f052fd29-e898-4ad0-ad45-57f7841f8a38

import Mathlib
import Definitions.hex_b9.hex_12.Def_F3SubsetSum_QuotientAlgebra
import Definitions.hex_2a.hex_22.Def_F3SubsetSum_Supplement_DegreeOfRegularity
import Definitions.hex_31.hex_67.Def_F3SubsetSum_TruncatedRing
import Theorems.hex_64.hex_b8.Thm_F3SubsetSum_theorem_4_12

set_option autoImplicit false

namespace Theorem23Proof

open F3SubsetSum F3SubsetSum.Supplement MvPolynomial

/-! ### Part 1: Top-degree parts and deterministic upper bound -/

private lemma topPart_eq_self_of_isHomogeneous {σ K : Type*} [CommRing K]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    topPart p = p := by
  by_cases h0 : p = 0
  · subst h0
    simp [topPart]
  · simp [topPart, hp.totalDegree h0, homogeneousComponent_eq_self hp]

private lemma isHomogeneous_linForm {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) :
    (linForm a).IsHomogeneous 1 := by
  unfold linForm
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (a j) j

private lemma topPart_linForm_sq {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) :
    topPart (linForm a ^ 2) = linForm a ^ 2 :=
  topPart_eq_self_of_isHomogeneous (by simpa using (isHomogeneous_linForm a).pow 2)

private lemma topPart_X_cube {K : Type*} [CommRing K] {n : ℕ} (j : Fin n) :
    topPart ((X j : MvPolynomial (Fin n) K) ^ 3) = (X j : MvPolynomial (Fin n) K) ^ 3 :=
  topPart_eq_self_of_isHomogeneous (isHomogeneous_X_pow j 3)

noncomputable def fam {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 3)) :
    Fin m ⊕ Fin n → MvPolynomial (Fin n) (ZMod 3) :=
  Sum.elim (fun i : Fin m => (linForm (cols A i)) ^ 2)
    (fun j : Fin n => (X j : MvPolynomial (Fin n) (ZMod 3)) ^ 3)

private noncomputable def topIdeal {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 3)) :
    Ideal (MvPolynomial (Fin n) (ZMod 3)) :=
  Ideal.span (Set.range fun idx => topPart (fam A idx))

private lemma linForm_sq_mem_topIdeal {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 3)) (i : Fin m) :
    (linForm (cols A i)) ^ 2 ∈ topIdeal A := by
  rw [← topPart_linForm_sq]
  exact Ideal.subset_span ⟨Sum.inl i, rfl⟩

private lemma X_cube_mem_topIdeal {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 3)) (j : Fin n) :
    (X j : MvPolynomial (Fin n) (ZMod 3)) ^ 3 ∈ topIdeal A := by
  rw [← topPart_X_cube]
  exact Ideal.subset_span ⟨Sum.inr j, rfl⟩

private lemma monomial_mem_topIdeal_of_ge_three {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 3))
    {s : Fin n →₀ ℕ} (c : ZMod 3) (hj : ∃ j : Fin n, 3 ≤ s j) :
    monomial s c ∈ topIdeal A := by
  obtain ⟨j, hj3⟩ := hj
  have hle : Finsupp.single j 3 ≤ s := by
    intro k
    by_cases hk : k = j
    · subst hk; simpa using hj3
    · simp [hk]
  have heq : monomial s c =
      (X j : MvPolynomial (Fin n) (ZMod 3)) ^ 3 * monomial (s - Finsupp.single j 3) c := by
    rw [X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le hle]
  rw [heq]
  exact Ideal.mul_mem_right _ (topIdeal A) (X_cube_mem_topIdeal A j)

lemma degReg_le_two_mul_add_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 3)) :
    degReg (fam A) ≤ ((2 * n + 1 : ℕ) : ℕ∞) := by
  refine iInf₂_le (2 * n + 1) ?_
  intro s hs
  apply monomial_mem_topIdeal_of_ge_three
  by_contra hlt
  push Not at hlt
  have hsum : (s.sum fun _ e => e) ≤ 2 * n := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j : Fin n, s j ≤ ∑ _j : Fin n, 2 := Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (hlt j)
      _ = 2 * n := by simp [mul_comm]
  omega

/-! ### Part 2: `Phi` surjectivity implies `degReg ≤ D` -/

private lemma isHomogeneous_toPoly {K : Type*} [CommRing K] {n q d : ℕ} (v : Rd K n q d) :
    (Rd.toPoly K n q d v).IsHomogeneous d := by
  classical
  simp only [Rd.toPoly, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine IsHomogeneous.sum _ _ _ fun α _ => ?_
  refine isHomogeneous_monomial (v α) ?_
  rw [Finsupp.degree_eq_sum]
  simpa [ReducedMono.toFinsupp] using α.property

private lemma reducedMono_toFinsupp_inj {n q d : ℕ} {α β : ReducedMono n q d}
    (h : α.toFinsupp = β.toFinsupp) : α = β := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  simpa [ReducedMono.toFinsupp] using congrArg (fun t => t j) h

lemma degReg_le_of_surjective {n m D : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 3))
    (hD : 2 ≤ D) (hPhi : Function.Surjective (Phi (ZMod 3) 3 (cols A) D)) :
    degReg (fam A) ≤ (D : ℕ∞) := by
  classical
  refine iInf₂_le D ?_
  intro s hs
  by_cases hj : ∃ j : Fin n, 3 ≤ s j
  · exact monomial_mem_topIdeal_of_ge_three A 1 hj
  · push Not at hj
    have hs_sum : ∑ j : Fin n, s j = D := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
      exact hs
    let β : ReducedMono n 3 D := ⟨fun j => ⟨s j, hj j⟩, hs_sum⟩
    have hβ : β.toFinsupp = s := by
      ext j
      simp [β, ReducedMono.toFinsupp]
    obtain ⟨Q, hQ⟩ := hPhi (Pi.single β (1 : ZMod 3))
    let P : MvPolynomial (Fin n) (ZMod 3) :=
      ∑ i : Fin m, (linForm (cols A i)) ^ 2 * Rd.toPoly (ZMod 3) n 3 (D - 2) (Q i)
    have hP_mem : P ∈ topIdeal A := by
      refine Ideal.sum_mem _ fun i _ => ?_
      exact Ideal.mul_mem_right _ (topIdeal A) (linForm_sq_mem_topIdeal A i)
    have hP_hom : P.IsHomogeneous D := by
      refine IsHomogeneous.sum _ _ _ fun i _ => ?_
      have h1 : ((linForm (cols A i)) ^ 2).IsHomogeneous 2 := by
        simpa using (isHomogeneous_linForm (cols A i)).pow 2
      have h2 : (Rd.toPoly (ZMod 3) n 3 (D - 2) (Q i)).IsHomogeneous (D - 2) :=
        isHomogeneous_toPoly (Q i)
      have hadd : 2 + (D - 2) = D := by omega
      simpa [hadd] using h1.mul h2
    have hdiff_hom : (P - monomial s (1 : ZMod 3)).IsHomogeneous D := by
      refine hP_hom.sub (isHomogeneous_monomial 1 ?_)
      rw [Finsupp.degree_eq_sum]
      exact hs_sum
    have hcoeff_zero : ∀ γ : ReducedMono n 3 D, coeff γ.toFinsupp (P - monomial s (1 : ZMod 3)) = 0 := by
      intro γ
      have h1 : coeff γ.toFinsupp P = (Phi (ZMod 3) 3 (cols A) D Q) γ := by
        simp [P, Phi, mulMap, Rd.ofPoly, coeff_sum]
      rw [coeff_sub, h1, hQ, ← hβ, coeff_monomial, Pi.single_apply]
      by_cases heq : β = γ
      · simp [heq]
      · have hne : β.toFinsupp ≠ γ.toFinsupp := fun h => heq (reducedMono_toFinsupp_inj h)
        have hne' : γ ≠ β := fun h => heq h.symm
        simp [hne, hne']
    have hdiff_mem : P - monomial s (1 : ZMod 3) ∈ topIdeal A := by
      rw [(P - monomial s (1 : ZMod 3)).as_sum]
      refine Ideal.sum_mem _ fun t ht => ?_
      refine monomial_mem_topIdeal_of_ge_three A _ ?_
      by_contra hlt
      push Not at hlt
      have ht_sum : ∑ j : Fin n, t j = D := by
        have ht' := hdiff_hom.degree_eq_sum_deg_support ht
        have : ∑ j ∈ t.support, t j = ∑ j : Fin n, t j := by
          rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum]
        omega
      let γ : ReducedMono n 3 D := ⟨fun j => ⟨t j, hlt j⟩, ht_sum⟩
      have hγ : γ.toFinsupp = t := by
        ext j
        simp [γ, ReducedMono.toFinsupp]
      have hcz : coeff t (P - monomial s (1 : ZMod 3)) = 0 := by
        rw [← hγ]
        exact hcoeff_zero γ
      exact (mem_support_iff.mp ht) hcz
    have heq : monomial s (1 : ZMod 3) = P - (P - monomial s (1 : ZMod 3)) := by abel
    rw [heq]
    exact Ideal.sub_mem _ hP_mem hdiff_mem

/-! ### Part 3: Block-splitting probability bound for `n² < m` -/

private lemma phi_apply {K : Type*} [CommRing K] {n m : ℕ} (q : ℕ) (a : Fin m → Fin n → K) (D : ℕ)
    (Q : Fin m → Rd K n q (D - 2)) :
    Phi K q a D Q = ∑ i, mulMap K n q (linForm (a i) ^ 2) (D - 2) D (Q i) := by
  simp [Phi]

private lemma surj_of_sub {K : Type*} [CommRing K] {n m B : ℕ} (q : ℕ)
    (A : Matrix (Fin n) (Fin m) K) (D : ℕ) (f : Fin B → Fin m) (hf : Function.Injective f)
    (h : Function.Surjective (Phi K q (cols (A.submatrix id f)) D)) :
    Function.Surjective (Phi K q (cols A) D) := by
  intro y
  obtain ⟨Q', hQ'⟩ := h y
  refine ⟨Function.extend f Q' 0, ?_⟩
  rw [phi_apply] at hQ' ⊢
  rw [← hQ']
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [Function.Embedding.coeFn_mk, hf.extend_apply]
    rfl
  · intro i _ hi
    have : ¬ ∃ i', f i' = i := by
      rintro ⟨i', rfl⟩
      exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ i'))
    rw [Function.extend_apply' _ _ _ this]
    simp

private def bcol {k B m : ℕ} (h : k * B ≤ m) (ℓ : Fin k) (i : Fin B) : Fin m :=
  ⟨ℓ * B + i, by
    have h1 : (ℓ : ℕ) * B + i < (ℓ + 1) * B := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left i.isLt _
    have h2 : ((ℓ : ℕ) + 1) * B ≤ k * B := Nat.mul_le_mul_right _ ℓ.isLt
    omega⟩

private def rcol {k B m : ℕ} (h : k * B ≤ m) (j : Fin (m - k * B)) : Fin m :=
  ⟨k * B + j, by omega⟩

private lemma bcol_inj {k B m : ℕ} (h : k * B ≤ m) (ℓ : Fin k) : Function.Injective (bcol h ℓ) := by
  intro i i' e
  simp only [bcol, Fin.mk.injEq, Nat.add_left_cancel_iff] at e
  exact Fin.ext e

private lemma block_count {R : Type*} [Fintype R] [DecidableEq R] {n m k B : ℕ} (h : k * B ≤ m)
    (Bad : Finset (Matrix (Fin n) (Fin B) R)) :
    (Finset.univ.filter (fun A : Matrix (Fin n) (Fin m) R =>
      ∀ ℓ : Fin k, A.submatrix id (bcol h ℓ) ∈ Bad)).card ≤
      Bad.card ^ k * Fintype.card R ^ (n * (m - k * B)) := by
  classical
  let φ : Matrix (Fin n) (Fin m) R →
      (Fin k → Matrix (Fin n) (Fin B) R) × Matrix (Fin n) (Fin (m - k * B)) R :=
    fun A => (fun ℓ => A.submatrix id (bcol h ℓ), A.submatrix id (rcol h))
  have hinj : Function.Injective φ := by
    intro A A' e
    simp only [φ, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    ext j c
    by_cases hc : (c : ℕ) < k * B
    · have hB : 0 < B := by
        rcases Nat.eq_zero_or_pos B with hB | hB
        · subst hB; simp at hc
        · exact hB
      have hl : (c : ℕ) / B < k := (Nat.div_lt_iff_lt_mul hB).2 hc
      have := congrFun (congrFun (congrFun e1 ⟨(c : ℕ) / B, hl⟩) j) ⟨(c : ℕ) % B, Nat.mod_lt _ hB⟩
      simp only [Matrix.submatrix_apply, id] at this
      have hcc : bcol h ⟨(c : ℕ) / B, hl⟩ ⟨(c : ℕ) % B, Nat.mod_lt _ hB⟩ = c := by
        apply Fin.ext
        simp only [bcol]
        exact Nat.div_add_mod' c B
      rwa [hcc] at this
    · have := congrFun (congrFun e2 j) ⟨(c : ℕ) - k * B, by omega⟩
      simp only [Matrix.submatrix_apply, id] at this
      have hcc : rcol h ⟨(c : ℕ) - k * B, by omega⟩ = c := by
        apply Fin.ext
        simp only [rcol]
        omega
      rwa [hcc] at this
  calc (Finset.univ.filter (fun A : Matrix (Fin n) (Fin m) R =>
          ∀ ℓ : Fin k, A.submatrix id (bcol h ℓ) ∈ Bad)).card
      ≤ ((Fintype.piFinset (fun _ : Fin k => Bad)) ×ˢ
          (Finset.univ : Finset (Matrix (Fin n) (Fin (m - k * B)) R))).card := by
        apply Finset.card_le_card_of_injOn φ
        · intro A hA
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset,
            Finset.coe_univ, Set.mem_univ, and_true]
          exact hA
        · exact hinj.injOn
    _ = Bad.card ^ k * Fintype.card R ^ (n * (m - k * B)) := by
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.card_univ]
        congr 1
        have : Fintype.card (Matrix (Fin n) (Fin (m - k * B)) R) =
            Fintype.card (Fin n → Fin (m - k * B) → R) :=
          Fintype.card_congr (Equiv.refl _)
        rw [this]
        simp [← pow_mul, mul_comm]

private lemma ceil_sq (n : ℕ) (hn : 0 < n) :
    ⌈500 * (n : ℝ) ^ 2 / ((n ^ 2 : ℕ) : ℝ)⌉₊ = 500 := by
  have : ((n ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_pow, mul_div_assoc, div_self (by positivity), mul_one]
  simp

open Classical in
lemma nonsurj_bound_gt_sq {n m : ℕ} (hn : 500 ≤ n) (hlt : n ^ 2 < m) :
    ((Finset.univ.filter fun A : Matrix (Fin n) (Fin m) (ZMod 3) =>
        ¬ Function.Surjective (Phi (ZMod 3) 3 (cols A) 500)).card : ℝ) / (3 : ℝ) ^ (n * m) ≤
      Real.exp (-(m : ℝ) / 800) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set B := n ^ 2
  set k := m / B
  have hB : 0 < B := by positivity
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hB).2 (by omega)
  have hkB : k * B ≤ m := Nat.div_mul_le_self m B
  have hm2 : m < 2 * (k * B) := by
    have h1 := Nat.lt_mul_div_succ m hB
    have e : B * (m / B + 1) = k * B + B := by simp only [k]; ring
    have h2 : B ≤ k * B := Nat.le_mul_of_pos_left B hk
    omega
  set Bad := Finset.univ.filter fun A' : Matrix (Fin n) (Fin B) (ZMod 3) =>
    ¬ Function.Surjective (Phi (ZMod 3) 3 (cols A') 500)
  have hsub : (Finset.univ.filter fun A : Matrix (Fin n) (Fin m) (ZMod 3) =>
      ¬ Function.Surjective (Phi (ZMod 3) 3 (cols A) 500)) ⊆
      Finset.univ.filter (fun A : Matrix (Fin n) (Fin m) (ZMod 3) =>
        ∀ ℓ : Fin k, A.submatrix id (bcol hkB ℓ) ∈ Bad) := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hA ⊢
    intro ℓ hs
    exact hA (surj_of_sub 3 A 500 _ (bcol_inj hkB ℓ) hs)
  have hcount := (Finset.card_le_card hsub).trans (block_count hkB Bad)
  rw [ZMod.card] at hcount
  have h412 := F3SubsetSum.theorem_4_12 3 (by decide) n B
    (by simp only [B]; rw [sq]; exact Nat.mul_le_mul_right n hn) le_rfl
  rw [show ⌈500 * (n : ℝ) ^ 2 / (B : ℝ)⌉₊ = 500 from ceil_sq n (by omega)] at h412
  have hbad : (Bad.card : ℝ) ≤ Real.exp (-(B : ℝ) / 400) * (3 : ℝ) ^ (n * B) := by
    rwa [div_le_iff₀ (by positivity)] at h412
  have hcR : ((Finset.univ.filter fun A : Matrix (Fin n) (Fin m) (ZMod 3) =>
      ¬ Function.Surjective (Phi (ZMod 3) 3 (cols A) 500)).card : ℝ) ≤
      (Bad.card : ℝ) ^ k * (3 : ℝ) ^ (n * (m - k * B)) := by exact_mod_cast hcount
  rw [div_le_iff₀ (by positivity)]
  refine hcR.trans ?_
  have hexp : n * m = n * B * k + n * (m - k * B) := by
    have e : m = k * B + (m - k * B) := by omega
    conv_lhs => rw [e]
    ring
  calc (Bad.card : ℝ) ^ k * (3 : ℝ) ^ (n * (m - k * B))
      ≤ (Real.exp (-(B : ℝ) / 400) * (3 : ℝ) ^ (n * B)) ^ k * (3 : ℝ) ^ (n * (m - k * B)) := by
        gcongr
    _ = Real.exp (-(B : ℝ) / 400) ^ k * (3 : ℝ) ^ (n * m) := by
        rw [mul_pow, hexp, pow_add, pow_mul]; ring
    _ ≤ Real.exp (-(m : ℝ) / 800) * (3 : ℝ) ^ (n * m) := by
        gcongr
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        have : (m : ℝ) < 2 * ((k : ℝ) * B) := by exact_mod_cast hm2
        nlinarith

/-! ### Part 4: Real bounds and good/bad complement transfer -/

lemma two_lt_logb : (2 : ℝ) < Real.logb (3 / 2) 3 := by
  rw [Real.logb]
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog]
  have h1 : (2 : ℝ) * Real.log (3 / 2 : ℝ) = Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
  rw [h1]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma int_ceil_eq_nat_ceil {x : ℝ} (hx : 0 ≤ x) : ⌈x⌉ = (⌈x⌉₊ : ℤ) := by
  rw [Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩
  · by_cases h0 : ⌈x⌉₊ = 0
    · have hx0 : x = 0 := le_antisymm (Nat.ceil_eq_zero.mp h0) hx
      simp [hx0]
    · have h1 : 1 ≤ ⌈x⌉₊ := Nat.pos_of_ne_zero h0
      have hlt : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp (by omega)
      rw [Nat.cast_sub h1, Nat.cast_one] at hlt
      exact_mod_cast hlt
  · exact_mod_cast Nat.le_ceil x

lemma card_matrix_ZMod3 (n m : ℕ) :
    Fintype.card (Matrix (Fin n) (Fin m) (ZMod 3)) = 3 ^ (n * m) := by
  have heq : Fintype.card (Matrix (Fin n) (Fin m) (ZMod 3)) =
      Fintype.card (Fin n → Fin m → ZMod 3) :=
    Fintype.card_congr (Equiv.refl _)
  rw [heq]
  simp [ZMod.card, ← pow_mul, mul_comm]

open Classical in
lemma good_frac_ge_of_bad_le {n m : ℕ}
    (Bad Good : Finset (Matrix (Fin n) (Fin m) (ZMod 3)))
    (hsub : Badᶜ ⊆ Good) (c : ℝ)
    (hbad : (Bad.card : ℝ) / (3 : ℝ) ^ (n * m) ≤ Real.exp (-(c * m))) :
    1 - Real.exp (-(c * m)) ≤ (Good.card : ℝ) / (3 : ℝ) ^ (n * m) := by
  have hcard_nat : 3 ^ (n * m) ≤ Bad.card + Good.card := by
    calc 3 ^ (n * m) = Fintype.card (Matrix (Fin n) (Fin m) (ZMod 3)) := (card_matrix_ZMod3 n m).symm
      _ = Bad.card + Badᶜ.card := (Finset.card_add_card_compl Bad).symm
      _ ≤ Bad.card + Good.card := Nat.add_le_add_left (Finset.card_le_card hsub) _
  have hcard : (3 : ℝ) ^ (n * m) ≤ (Bad.card : ℝ) + (Good.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hpow : (0 : ℝ) < (3 : ℝ) ^ (n * m) := by positivity
  have hdiv : (1 : ℝ) ≤ (Bad.card : ℝ) / (3 : ℝ) ^ (n * m) + (Good.card : ℝ) / (3 : ℝ) ^ (n * m) := by
    rw [← add_div, one_le_div hpow]
    exact hcard
  linarith

end Theorem23Proof

open Classical in
theorem solution :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ κ : ℝ, Real.logb (3 / 2) 3 < κ →
        ∀ n m : ℕ, 1 ≤ n → κ * n ≤ m →
          1 - Real.exp (-(c * m)) ≤
            ((Finset.univ.filter fun A : Matrix (Fin n) (Fin m) (ZMod 3) =>
                F3SubsetSum.Supplement.degReg
                    (Sum.elim (fun i : Fin m => (F3SubsetSum.linForm (F3SubsetSum.cols A i)) ^ 2)
                      (fun j : Fin n => (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) ^ 3)) ≤
                  ((⌊C * (⌈(n : ℝ) ^ 2 / m⌉ : ℝ)⌋₊ : ℕ) : ℕ∞)).card : ℝ) /
              (3 : ℝ) ^ (n * m) := by
  refine ⟨1500, 1 / 800, by norm_num, by norm_num, ?_⟩
  intro κ hκ n m hn hm_ge
  have h2κ : (2 : ℝ) < κ := lt_trans Theorem23Proof.two_lt_logb hκ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n_lt_m_real : (2 : ℝ) * n < m := by nlinarith
  have h2n_lt_m : 2 * n < m := by exact_mod_cast h2n_lt_m_real
  have hm_pos : 0 < m := by omega
  have hq_nonneg : 0 ≤ (n : ℝ) ^ 2 / m := by positivity
  have hq_pos : 0 < (n : ℝ) ^ 2 / m := by positivity
  set K : ℕ := ⌈(n : ℝ) ^ 2 / m⌉₊
  have hK_pos : 1 ≤ K := Nat.ceil_pos.mpr hq_pos
  have hceil_eq : (⌈(n : ℝ) ^ 2 / m⌉ : ℝ) = (K : ℝ) := by
    rw [Theorem23Proof.int_ceil_eq_nat_ceil hq_nonneg, Int.cast_natCast]
  have hfloor_eq : ⌊(1500 : ℝ) * (⌈(n : ℝ) ^ 2 / m⌉ : ℝ)⌋₊ = 1500 * K := by
    rw [hceil_eq]
    have : (1500 : ℝ) * (K : ℝ) = ((1500 * K : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  rw [hfloor_eq]
  have hKm_real : (n : ℝ) ^ 2 ≤ (K : ℝ) * m := by
    have h1 := Nat.le_ceil ((n : ℝ) ^ 2 / m)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    rwa [div_le_iff₀ hmR] at h1
  have hKm : n ^ 2 ≤ K * m := by exact_mod_cast hKm_real
  let Good : Finset (Matrix (Fin n) (Fin m) (ZMod 3)) :=
    Finset.univ.filter fun A =>
      F3SubsetSum.Supplement.degReg (Theorem23Proof.fam A) ≤ ((1500 * K : ℕ) : ℕ∞)
  change 1 - Real.exp (-((1 / 800 : ℝ) * m)) ≤ (Good.card : ℝ) / (3 : ℝ) ^ (n * m)
  by_cases hcase1 : n < 500 ∨ m < 500 * n
  · have hdet : 2 * n + 1 ≤ 1500 * K := by
      rcases hcase1 with hn500 | hm500
      · nlinarith
      · have hnn : n * n ≤ (500 * K) * n := by
          calc n * n = n ^ 2 := by ring
            _ ≤ K * m := hKm
            _ ≤ K * (500 * n) := Nat.mul_le_mul_left K (le_of_lt hm500)
            _ = (500 * K) * n := by ring
        have hn_le : n ≤ 500 * K := Nat.le_of_mul_le_mul_right hnn hn
        nlinarith
    have hgood_univ : Good = Finset.univ := by
      ext A
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Theorem23Proof.degReg_le_two_mul_add_one A).trans (by exact_mod_cast hdet)
    rw [hgood_univ, Finset.card_univ, Theorem23Proof.card_matrix_ZMod3]
    push_cast
    rw [div_self (by positivity)]
    have hexp_pos : 0 < Real.exp (-((1 / 800 : ℝ) * m)) := Real.exp_pos _
    linarith
  · push Not at hcase1
    obtain ⟨hn500, hm500⟩ := hcase1
    by_cases hcase2 : m ≤ n ^ 2
    · set D : ℕ := ⌈500 * (n : ℝ) ^ 2 / m⌉₊
      have hD2 : 2 ≤ D := by
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
        have hleR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hcase2
        have h500 : (500 : ℝ) ≤ 500 * (n : ℝ) ^ 2 / m := by
          rw [le_div_iff₀ hmR]
          nlinarith
        have h500D : (500 : ℝ) ≤ D := h500.trans (Nat.le_ceil _)
        have h500D_nat : 500 ≤ D := by exact_mod_cast h500D
        omega
      have hD_le : D ≤ 1500 * K := by
        have hD_le_500K : D ≤ 500 * K := by
          apply Nat.ceil_le.mpr
          have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
          rw [div_le_iff₀ hmR]
          push_cast
          nlinarith
        omega
      let Bad : Finset (Matrix (Fin n) (Fin m) (ZMod 3)) :=
        Finset.univ.filter fun A => ¬ Function.Surjective (F3SubsetSum.Phi (ZMod 3) 3 (F3SubsetSum.cols A) D)
      have hsub : Badᶜ ⊆ Good := by
        intro A hA
        simp only [Bad, Good, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hA ⊢
        exact (Theorem23Proof.degReg_le_of_surjective A hD2 hA).trans (by exact_mod_cast hD_le)
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have h412 := F3SubsetSum.theorem_4_12 3 (by decide) n m hm500 hcase2
      have hbad : (Bad.card : ℝ) / (3 : ℝ) ^ (n * m) ≤ Real.exp (-((1 / 800 : ℝ) * m)) := by
        refine h412.trans ?_
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      exact Theorem23Proof.good_frac_ge_of_bad_le Bad Good hsub (1 / 800) hbad
    · have hm_gt : n ^ 2 < m := Nat.lt_of_not_le hcase2
      have h500_le : 500 ≤ 1500 * K := by nlinarith
      let Bad : Finset (Matrix (Fin n) (Fin m) (ZMod 3)) :=
        Finset.univ.filter fun A => ¬ Function.Surjective (F3SubsetSum.Phi (ZMod 3) 3 (F3SubsetSum.cols A) 500)
      have hsub : Badᶜ ⊆ Good := by
        intro A hA
        simp only [Bad, Good, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hA ⊢
        exact (Theorem23Proof.degReg_le_of_surjective A (by decide) hA).trans (by exact_mod_cast h500_le)
      have hbad : (Bad.card : ℝ) / (3 : ℝ) ^ (n * m) ≤ Real.exp (-((1 / 800 : ℝ) * m)) := by
        have hb := Theorem23Proof.nonsurj_bound_gt_sq hn500 hm_gt
        have heq : -(m : ℝ) / 800 = -((1 / 800 : ℝ) * m) := by ring
        rwa [heq] at hb
      exact Theorem23Proof.good_frac_ge_of_bad_le Bad Good hsub (1 / 800) hbad
