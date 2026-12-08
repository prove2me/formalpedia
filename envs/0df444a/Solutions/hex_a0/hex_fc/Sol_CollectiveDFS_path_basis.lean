-- Prove2me | solution 1 for CollectiveDFS.path_basis
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:01:23.05205+00:00
-- url     : https://prove2.me/submissions/c46bcd65-c7ce-42ea-816e-c3cbe8c76915

import Mathlib
import Definitions.hex_0b.hex_7e.Def_CollectiveDFS_dfs
import Definitions.hex_7d.hex_b9.Def_CollectiveDFS_LegalJ
import Definitions.hex_99.hex_d5.Def_CollectiveDFS_LegalM
import Definitions.hex_1e.hex_2e.Def_CollectiveDFS_IsPath
import Definitions.hex_55.hex_83.Def_CollectiveDFS_pathSpace

open QAlgorithms CollectiveDFS

/-! ### Part 1: Basic linear-algebra helpers, Hermiticity, and orthogonality -/

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) v = v := by
  ext x
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) = Matrix.toEuclideanLin (A * B) ψ := by
  ext x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin A.conjTranspose v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma pauli_isHermitian (α : Fin 3) : (pauli α).IsHermitian := by
  fin_cases α <;>
  · ext a b
    cases a <;> cases b <;>
      simp [Matrix.conjTranspose_apply, pauli, pauliX, pauliY, pauliZ]

private lemma onWire_isHermitian {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (onWire i A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onWire, Matrix.of_apply]
  have hiff : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hentry := congrFun (congrFun hA (x i)) (y i)
    simpa [Matrix.conjTranspose_apply] using hentry
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private lemma partialS_isHermitian (n k : ℕ) (α : Fin 3) :
    (partialS n k α).IsHermitian := by
  unfold partialS
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => onWire_isHermitian i (pauli_isHermitian α)

private lemma partialCasimir_isHermitian (n k : ℕ) :
    (partialCasimir n k).IsHermitian := by
  unfold partialCasimir
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, partialS_isHermitian n k α]

private lemma ker_sub_real_smul_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) :
    LinearMap.ker (Matrix.toEuclideanLin (M - (μ₁ : ℂ) • (1 : Matrix ι ι ℂ))) ⟂
      LinearMap.ker (Matrix.toEuclideanLin (M - (μ₂ : ℂ) • (1 : Matrix ι ι ℂ))) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  simp only [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, sub_eq_zero] at hu hv
  have h1 : inner ℂ (Matrix.toEuclideanLin M u) v = inner ℂ u (Matrix.toEuclideanLin M v) := by
    rw [inner_toEuclideanLin_left, hM]
  rw [hu, hv, inner_smul_left, inner_smul_right] at h1
  simp only [Complex.conj_ofReal] at h1
  have hsub : ((μ₁ : ℂ) - (μ₂ : ℂ)) * inner ℂ u v = 0 := by linear_combination h1
  have hneC : (μ₁ : ℂ) - (μ₂ : ℂ) ≠ 0 := fun h => hne (Complex.ofReal_injective (sub_eq_zero.mp h))
  exact (mul_eq_zero.mp hsub).resolve_left hneC

private lemma casimirEig_injective :
    Function.Injective (fun j2 : ℕ => ((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1)) := by
  intro a b hab
  have hfactor : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 2) = 0 := by linarith
  have hpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) + 2 := by positivity
  have hsub : (a : ℝ) - (b : ℝ) = 0 := (mul_eq_zero.mp hfactor).resolve_right hpos.ne'
  exact Nat.cast_injective (sub_eq_zero.mp hsub)

private lemma casimirEigenspace_orthogonal (n k j2 j2' : ℕ) (hne : j2 ≠ j2') :
    casimirEigenspace n k j2 ⟂ casimirEigenspace n k j2' := by
  unfold casimirEigenspace
  have h1 : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) =
      ((((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (((j2' : ℂ) / 2) * ((j2' : ℂ) / 2 + 1)) =
      ((((j2' : ℝ) / 2) * ((j2' : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2]
  exact ker_sub_real_smul_orthogonal (partialCasimir_isHermitian n k)
    (fun h => hne (casimirEig_injective h))

private lemma szEigenspace_orthogonal (n : ℕ) (m2 m2' : ℤ) (hne : m2 ≠ m2') :
    szEigenspace n m2 ⟂ szEigenspace n m2' := by
  unfold szEigenspace
  have hH : ((1 / 2 : ℂ) • partialS n n 2).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hhalf, partialS_isHermitian n n 2]
  have h1 : ((m2 : ℂ) / 2) = (((m2 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((m2' : ℂ) / 2) = (((m2' : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2]
  refine ker_sub_real_smul_orthogonal hH fun h => hne ?_
  have h' : (m2 : ℝ) = (m2' : ℝ) := by linarith
  exact Int.cast_injective h'

private lemma pathSpace_orthogonal_of_ne {n : ℕ} {p q : Fin n → ℕ} {m2 m2' : ℤ}
    (hne : p ≠ q ∨ m2 ≠ m2') :
    pathSpace p m2 ⟂ pathSpace q m2' := by
  rcases hne with hpq | hm
  · have ⟨k, hk⟩ : ∃ k : Fin n, p k ≠ q k := by
      by_contra h
      push Not at h
      exact hpq (funext h)
    have hle1 : pathSpace p m2 ≤ casimirEigenspace n ((k : ℕ) + 1) (p k) :=
      inf_le_left.trans (iInf_le _ k)
    have hle2 : pathSpace q m2' ≤ casimirEigenspace n ((k : ℕ) + 1) (q k) :=
      inf_le_left.trans (iInf_le _ k)
    exact (casimirEigenspace_orthogonal n ((k : ℕ) + 1) (p k) (q k) hk).mono hle1 hle2
  · exact (szEigenspace_orthogonal n m2 m2' hm).mono inf_le_right inf_le_right

private noncomputable def sz (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • partialS n n 2

private lemma mem_casimirEigenspace_iff {n k j2 : ℕ} {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ casimirEigenspace n k j2 ↔
      Matrix.toEuclideanLin (partialCasimir n k) v =
        (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v := by
  simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero]

private lemma mem_szEigenspace_iff {n : ℕ} {m2 : ℤ} {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ szEigenspace n m2 ↔
      Matrix.toEuclideanLin (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [szEigenspace, sz, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero]

private lemma mem_pathSpace_iff {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ pathSpace p m2 ↔
      (∀ k : Fin n, Matrix.toEuclideanLin (partialCasimir n ((k : ℕ) + 1)) v =
        (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • v) ∧
      Matrix.toEuclideanLin (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [pathSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_casimirEigenspace_iff,
    mem_szEigenspace_iff]

/-! ### Part 2: `su(2)` algebra for `partialS`, `sz`, `sPlus`, `sMinus`, `partialCasimir` -/

private lemma onWire_mul_same {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire i B = onWire i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  by_cases hxy : ∀ k, k ≠ i → x k = y k
  · rw [if_pos hxy]
    have hsplit : ∀ z : Qubits n,
        (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
          (if ∀ k, k ≠ i → z k = y k then B (z i) (y i) else 0) =
        if z = Function.update x i (z i) then A (x i) (z i) * B (z i) (y i) else 0 := by
      intro z
      have hiff : (∀ k, k ≠ i → x k = z k) ↔ z = Function.update x i (z i) := by
        constructor
        · intro h; ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, (h k hk).symm]
        · intro h k hk
          have := congrFun h k
          simpa [Function.update_of_ne hk] using this.symm
      by_cases hz : ∀ k, k ≠ i → x k = z k
      · have hzy : ∀ k, k ≠ i → z k = y k := fun k hk => (hz k hk).symm.trans (hxy k hk)
        rw [if_pos hz, if_pos hzy, if_pos (hiff.mp hz)]
      · rw [if_neg hz, zero_mul, if_neg (mt hiff.mpr hz)]
    simp_rw [hsplit]
    rw [Finset.sum_eq_add (Function.update x i false) (Function.update x i true)]
    · simp [add_comm]
    · intro h; have := congrFun h i; simp at this
    · intro z _ ⟨hzf, hzt⟩
      have hne : z ≠ Function.update x i (z i) := by
        cases hzi : z i
        · simpa [hzi] using hzf
        · simpa [hzi] using hzt
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · have h2 : ¬ ∀ k, k ≠ i → z k = y k := fun h2 =>
        hxy (fun k hk => (h1 k hk).trans (h2 k hk))
      simp [h2]
    · simp [h1]

private lemma onWire_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    Commute (onWire i A) (onWire j B) := by
  unfold Commute SemiconjBy
  ext x y
  simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  have h1 : ∑ z : Qubits n,
      (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
      (if ∀ k, k ≠ j → z k = y k then B (z j) (y j) else 0) =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
    by_cases hxy : ∀ k, k ≠ i → k ≠ j → x k = y k
    · rw [if_pos hxy]
      let z0 : Qubits n := Function.update x i (y i)
      rw [Finset.sum_eq_single z0]
      · have hx : ∀ k, k ≠ i → x k = z0 k := fun k hk => by simp [z0, Function.update_of_ne hk]
        have hy : ∀ k, k ≠ j → z0 k = y k := fun k hk => by
          by_cases hki : k = i
          · subst hki; simp [z0]
          · simp [z0, Function.update_of_ne hki, hxy k hki hk]
        have hzi : z0 i = y i := by simp [z0]
        have hzj : z0 j = x j := by simp [z0, Function.update_of_ne hij.symm]
        rw [if_pos hx, if_pos hy, hzi, hzj]
      · intro z _ hz
        by_cases hxz : ∀ k, k ≠ i → x k = z k
        · by_cases hzy : ∀ k, k ≠ j → z k = y k
          · exfalso; apply hz; ext k
            by_cases hki : k = i
            · rw [hki]; simp [z0, hzy i hij]
            · simp [z0, Function.update_of_ne hki, (hxz k hki).symm]
          · simp [hzy]
        · simp [hxz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : ∀ k, k ≠ i → x k = z k
      · have hzy : ¬ ∀ k, k ≠ j → z k = y k := fun h =>
          hxy (fun k hki hkj => (hxz k hki).trans (h k hkj))
        simp [hzy]
      · simp [hxz]
  have h2 : ∑ z : Qubits n,
      (if ∀ k, k ≠ j → x k = z k then B (x j) (z j) else 0) *
      (if ∀ k, k ≠ i → z k = y k then A (z i) (y i) else 0) =
      if ∀ k, k ≠ j → k ≠ i → x k = y k then B (x j) (y j) * A (x i) (y i) else 0 := by
    by_cases hxy : ∀ k, k ≠ j → k ≠ i → x k = y k
    · rw [if_pos hxy]
      let z0 : Qubits n := Function.update x j (y j)
      rw [Finset.sum_eq_single z0]
      · have hx : ∀ k, k ≠ j → x k = z0 k := fun k hk => by simp [z0, Function.update_of_ne hk]
        have hy : ∀ k, k ≠ i → z0 k = y k := fun k hk => by
          by_cases hkj : k = j
          · subst hkj; simp [z0]
          · simp [z0, Function.update_of_ne hkj, hxy k hkj hk]
        have hzj : z0 j = y j := by simp [z0]
        have hzi : z0 i = x i := by simp [z0, Function.update_of_ne hij]
        rw [if_pos hx, if_pos hy, hzj, hzi]
      · intro z _ hz
        by_cases hxz : ∀ k, k ≠ j → x k = z k
        · by_cases hzy : ∀ k, k ≠ i → z k = y k
          · exfalso; apply hz; ext k
            by_cases hkj : k = j
            · rw [hkj]; simp [z0, hzy j hij.symm]
            · simp [z0, Function.update_of_ne hkj, (hxz k hkj).symm]
          · simp [hzy]
        · simp [hxz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : ∀ k, k ≠ j → x k = z k
      · have hzy : ¬ ∀ k, k ≠ i → z k = y k := fun h =>
          hxy (fun k hkj hki => (hxz k hkj).trans (h k hki))
        simp [hzy]
      · simp [hxz]
  rw [h1, h2]
  have hiff : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma onWire_smul {n : ℕ} (i : Fin n) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    onWire i (c • A) = c • onWire i A := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma onWire_sub {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i (A - B) = onWire i A - onWire i B := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

private lemma pauli_comm_01 : pauli 0 * pauli 1 - pauli 1 * pauli 0 = (2 * Complex.I) • pauli 2 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_12 : pauli 1 * pauli 2 - pauli 2 * pauli 1 = (2 * Complex.I) • pauli 0 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_20 : pauli 2 * pauli 0 - pauli 0 * pauli 2 = (2 * Complex.I) • pauli 1 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;>
    (rw [mul_assoc, Complex.I_mul_I]; ring)

private lemma partialS_comm_gen (n k : ℕ) (α β γ : Fin 3)
    (hcomm : pauli α * pauli β - pauli β * pauli α = (2 * Complex.I) • pauli γ) :
    partialS n k α * partialS n k β - partialS n k β * partialS n k α =
      (2 * Complex.I) • partialS n k γ := by
  unfold partialS
  set S := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => onWire i (pauli β) * onWire j (pauli α))]
  rw [← Finset.sum_sub_distrib]
  have hinner : ∀ i ∈ S,
      (∑ j ∈ S, onWire i (pauli α) * onWire j (pauli β)) -
      (∑ j ∈ S, onWire j (pauli β) * onWire i (pauli α)) =
      (2 * Complex.I) • onWire i (pauli γ) := by
    intro i hi
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [onWire_mul_same, onWire_mul_same, ← onWire_sub, hcomm, onWire_smul]
    · intro j _ hji
      rw [(onWire_commute_of_ne (Ne.symm hji) (pauli α) (pauli β)).eq, sub_self]
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]

private lemma partialS_comm_01 (n k : ℕ) :
    partialS n k 0 * partialS n k 1 - partialS n k 1 * partialS n k 0 =
      (2 * Complex.I) • partialS n k 2 := partialS_comm_gen n k 0 1 2 pauli_comm_01

private lemma partialS_comm_12 (n k : ℕ) :
    partialS n k 1 * partialS n k 2 - partialS n k 2 * partialS n k 1 =
      (2 * Complex.I) • partialS n k 0 := partialS_comm_gen n k 1 2 0 pauli_comm_12

private lemma partialS_comm_20 (n k : ℕ) :
    partialS n k 2 * partialS n k 0 - partialS n k 0 * partialS n k 2 =
      (2 * Complex.I) • partialS n k 1 := partialS_comm_gen n k 2 0 1 pauli_comm_20

private lemma casimir_comm_helper {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (X Y Z : R) (c : ℂ)
    (hXY : X * Y - Y * X = c • Z) (hZX : Z * X - X * Z = c • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  unfold Commute SemiconjBy
  have h1 : Y ^ 2 * X - X * Y ^ 2 = -(c • (Y * Z + Z * Y)) := by
    have hYX : Y * X - X * Y = -(c • Z) := by
      have := congrArg Neg.neg hXY; simpa [sub_eq_add_neg, add_comm] using this
    calc Y ^ 2 * X - X * Y ^ 2
        = Y * (Y * X - X * Y) + (Y * X - X * Y) * Y := by noncomm_ring
      _ = Y * (-(c • Z)) + (-(c • Z)) * Y := by rw [hYX]
      _ = -(c • (Y * Z + Z * Y)) := by
          simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
  have h2 : Z ^ 2 * X - X * Z ^ 2 = c • (Z * Y + Y * Z) := by
    calc Z ^ 2 * X - X * Z ^ 2
        = Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
      _ = Z * (c • Y) + (c • Y) * Z := by rw [hZX]
      _ = c • (Z * Y + Y * Z) := by simp [smul_add, mul_smul_comm, smul_mul_assoc]
  have hdiff : (X ^ 2 + Y ^ 2 + Z ^ 2) * X - X * (X ^ 2 + Y ^ 2 + Z ^ 2) = 0 := by
    have hX : X ^ 2 * X - X * X ^ 2 = 0 := by noncomm_ring
    calc (X ^ 2 + Y ^ 2 + Z ^ 2) * X - X * (X ^ 2 + Y ^ 2 + Z ^ 2)
        = (X ^ 2 * X - X * X ^ 2) + (Y ^ 2 * X - X * Y ^ 2) + (Z ^ 2 * X - X * Z ^ 2) := by
            noncomm_ring
      _ = 0 + -(c • (Y * Z + Z * Y)) + c • (Z * Y + Y * Z) := by rw [hX, h1, h2]
      _ = 0 := by rw [add_comm (Z * Y) (Y * Z)]; abel
  exact sub_eq_zero.mp hdiff

private lemma partialCasimir_commute_partialS_same (n k : ℕ) (α : Fin 3) :
    Commute (partialCasimir n k) (partialS n k α) := by
  have hC : partialCasimir n k =
      (1 / 4 : ℂ) • (partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2) := by
    unfold partialCasimir
    rw [Fin.sum_univ_three]
    simp only [sq, smul_mul_smul_comm, ← smul_add]
    congr 1; norm_num
  rw [hC]
  refine Commute.smul_left ?_ (1 / 4 : ℂ)
  fin_cases α
  · exact casimir_comm_helper (partialS n k 0) (partialS n k 1) (partialS n k 2)
      (2 * Complex.I) (partialS_comm_01 n k) (partialS_comm_20 n k)
  · have h := casimir_comm_helper (partialS n k 1) (partialS n k 2) (partialS n k 0)
      (2 * Complex.I) (partialS_comm_12 n k) (partialS_comm_01 n k)
    have heq : partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2 =
        partialS n k 1 ^ 2 + partialS n k 2 ^ 2 + partialS n k 0 ^ 2 := by abel
    rwa [heq]
  · have h := casimir_comm_helper (partialS n k 2) (partialS n k 0) (partialS n k 1)
      (2 * Complex.I) (partialS_comm_20 n k) (partialS_comm_12 n k)
    have heq : partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2 =
        partialS n k 2 ^ 2 + partialS n k 0 ^ 2 + partialS n k 1 ^ 2 := by abel
    rwa [heq]

private lemma partialCasimir_commute_partialS_total (n k : ℕ) (α : Fin 3) :
    Commute (partialCasimir n k) (partialS n n α) := by
  have hsplit : partialS n n α = partialS n k α +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < k), onWire i (pauli α) := by
    unfold partialS
    have hfilt : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
      ext i; simp
    rw [hfilt]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) < k) (fun i => onWire i (pauli α))).symm
  rw [hsplit]
  refine (partialCasimir_commute_partialS_same n k α).add_right ?_
  refine Commute.sum_right _ _ _ fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold partialCasimir
  refine Commute.sum_left _ _ _ fun β _ => ?_
  refine ((Commute.sum_left _ _ _ fun j hj => ?_).smul_left (1 / 2 : ℂ)).pow_left 2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  exact onWire_commute_of_ne hji (pauli β) (pauli α)

private noncomputable def sPlus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • (partialS n n 0 + Complex.I • partialS n n 1)

private noncomputable def sMinus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • (partialS n n 0 - Complex.I • partialS n n 1)

private lemma sPlus_conjTranspose (n : ℕ) : (sPlus n).conjTranspose = sMinus n := by
  unfold sPlus sMinus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    partialS_isHermitian n n 0, partialS_isHermitian n n 1]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hI : star Complex.I = -Complex.I := by simp
  rw [hhalf, hI, neg_smul, ← sub_eq_add_neg]

private lemma partialCasimir_commute_sMinus (n k : ℕ) :
    Commute (partialCasimir n k) (sMinus n) := by
  unfold sMinus
  exact ((partialCasimir_commute_partialS_total n k 0).sub_right
    ((partialCasimir_commute_partialS_total n k 1).smul_right Complex.I)).smul_right (1 / 2 : ℂ)

private lemma sz_mul_sMinus (n : ℕ) :
    sz n * sMinus n = sMinus n * (sz n - 1) := by
  unfold sz sMinus
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hZX : Z * X - X * Z = (2 * Complex.I) • Y := partialS_comm_20 n n
  have hZY : Z * Y - Y * Z = -(2 * Complex.I) • X := by
    have := congrArg Neg.neg (partialS_comm_12 n n)
    simpa [sub_eq_add_neg, add_comm, neg_smul] using this
  have hcomm : Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z = (-2 : ℂ) • (X - Complex.I • Y) := by
    have hstep1 : Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z =
        (Z * X - X * Z) - Complex.I • (Z * Y - Y * Z) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rw [hstep1, hZX, hZY, smul_smul, smul_sub, smul_smul]
    have h1 : Complex.I * -(2 * Complex.I) = 2 := by
      calc Complex.I * -(2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = -2 * (-1) := by rw [Complex.I_mul_I]
        _ = 2 := by ring
    have h2 : (-2 : ℂ) * Complex.I = -(2 * Complex.I) := by ring
    rw [h1, h2, neg_smul, neg_smul]
    abel
  have hscaled := congrArg ((1 / 4 : ℂ) • ·) hcomm
  have hlhs : (1 / 4 : ℂ) • (Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z) =
      (1 / 2 : ℂ) • Z * ((1 / 2 : ℂ) • (X - Complex.I • Y)) -
      (1 / 2 : ℂ) • (X - Complex.I • Y) * ((1 / 2 : ℂ) • Z) := by
    rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm]
    norm_num
  have hrhs : (1 / 4 : ℂ) • ((-2 : ℂ) • (X - Complex.I • Y)) =
      -((1 / 2 : ℂ) • (X - Complex.I • Y)) := by
    rw [smul_smul, ← neg_smul]; congr 1; norm_num
  rw [hlhs, hrhs] at hscaled
  rw [mul_sub, mul_one]
  have hadd := sub_eq_iff_eq_add.mp hscaled
  rw [hadd]
  abel

private lemma sPlus_mul_sMinus_sub (n : ℕ) :
    sPlus n * sMinus n - sMinus n * sPlus n = (2 : ℂ) • sz n := by
  unfold sPlus sMinus sz
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hXY : X * Y - Y * X = (2 * Complex.I) • Z := partialS_comm_01 n n
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
  have h1 : (X + Complex.I • Y) * (X - Complex.I • Y) -
      (X - Complex.I • Y) * (X + Complex.I • Y) = (-2 * Complex.I) • (X * Y - Y * X) := by
    simp only [add_mul, mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_add]
    have hc : (-2 * Complex.I : ℂ) = -(Complex.I + Complex.I) := by ring
    rw [hc, neg_smul, neg_smul, add_smul, add_smul]
    abel
  rw [h1, hXY, smul_smul, smul_smul, smul_smul]
  congr 1
  calc (1 / 2 : ℂ) * (1 / 2) * (-2 * Complex.I) * (2 * Complex.I)
      = -(Complex.I * Complex.I) := by ring
    _ = -(-1) := by rw [Complex.I_mul_I]
    _ = 2 * (1 / 2) := by norm_num

private lemma sMinus_mul_sPlus (n : ℕ) :
    sMinus n * sPlus n = partialCasimir n n - sz n ^ 2 - sz n := by
  unfold sMinus sPlus sz partialCasimir
  rw [Fin.sum_univ_three]
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hXY : X * Y - Y * X = (2 * Complex.I) • Z := partialS_comm_01 n n
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hexp : (X - Complex.I • Y) * (X + Complex.I • Y) =
      X ^ 2 + Y ^ 2 + Complex.I • (X * Y - Y * X) := by
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hI2, neg_smul, one_smul,
      sq, smul_sub]
    abel
  rw [smul_mul_smul_comm, hexp, hXY, smul_smul]
  have hII : Complex.I * (2 * Complex.I) = -2 := by
    calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = 2 * (-1) := by rw [hI2]
      _ = -2 := by ring
  rw [hII]
  have hsq : ∀ A : Matrix (Qubits n) (Qubits n) ℂ, ((1 / 2 : ℂ) • A) ^ 2 = (1 / 4 : ℂ) • A ^ 2 := by
    intro A; rw [sq, sq, smul_mul_smul_comm]; norm_num
  rw [hsq X, hsq Y, hsq Z]
  have hq : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
  rw [hq, smul_add, smul_add, smul_smul]
  have h2 : (1 / 4 : ℂ) * (-2) = -(1 / 2) := by norm_num
  rw [h2, neg_smul]
  abel

/-! ### Part 3: Ladder operators on `pathSpace` -/

private lemma sMinus_mem_pathSpace {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ pathSpace p m2) :
    Matrix.toEuclideanLin (sMinus n) v ∈ pathSpace p (m2 - 2) := by
  rw [mem_pathSpace_iff] at hv ⊢
  refine ⟨fun k => ?_, ?_⟩
  · rw [toEuclideanLin_mul_apply, (partialCasimir_commute_sMinus n ((k : ℕ) + 1)).eq,
      ← toEuclideanLin_mul_apply, hv.1 k, map_smul]
  · rw [toEuclideanLin_mul_apply, sz_mul_sMinus, ← toEuclideanLin_mul_apply, map_sub,
      LinearMap.sub_apply, toEuclideanLin_one_apply, hv.2]
    have hsub : ((m2 : ℂ) / 2) • v - v = (((m2 - 2 : ℤ) : ℂ) / 2) • v := by
      have : (((m2 - 2 : ℤ) : ℂ) / 2) = (m2 : ℂ) / 2 - 1 := by push_cast; ring
      rw [this, sub_smul, one_smul]
    rw [hsub, map_smul]

private lemma sPlus_eq_zero_of_highest {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ pathSpace p (p ⟨n - 1, by omega⟩)) :
    Matrix.toEuclideanLin (sPlus n) v = 0 := by
  rw [mem_pathSpace_iff] at hv
  have hcas : Matrix.toEuclideanLin (partialCasimir n n) v =
      (((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2 + 1)) • v := by
    have hk := hv.1 ⟨n - 1, by omega⟩
    have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
    rwa [hn1] at hk
  have hsz : Matrix.toEuclideanLin (sz n) v = ((p ⟨n - 1, by omega⟩ : ℂ) / 2) • v := by
    simpa using hv.2
  have hinner : inner ℂ (Matrix.toEuclideanLin (sPlus n) v) (Matrix.toEuclideanLin (sPlus n) v) = 0 := by
    rw [inner_toEuclideanLin_left, sPlus_conjTranspose, toEuclideanLin_mul_apply, sMinus_mul_sPlus]
    have hsz2 : Matrix.toEuclideanLin (sz n ^ 2) v =
        (((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2)) • v := by
      rw [sq, ← toEuclideanLin_mul_apply, hsz, map_smul, hsz, smul_smul]
    simp only [map_sub, LinearMap.sub_apply, hcas, hsz2, hsz, ← sub_smul]
    have hzero : ((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2 + 1) -
        ((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2) -
        ((p ⟨n - 1, by omega⟩ : ℂ) / 2) = 0 := by ring
    rw [hzero, zero_smul, inner_zero_right]
  exact inner_self_eq_zero.mp hinner

private lemma ladder_mem {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v0 : EuclideanSpace ℂ (Qubits n)} (hv0 : v0 ∈ pathSpace p (p ⟨n - 1, by omega⟩)) :
    ∀ r : ℕ, (Matrix.toEuclideanLin (sMinus n))^[r] v0 ∈
      pathSpace p ((p ⟨n - 1, by omega⟩ : ℤ) - 2 * (r : ℤ)) := by
  intro r
  induction r with
  | zero => simpa using hv0
  | succ r ih =>
    have hstep := sMinus_mem_pathSpace ih
    have heq : (p ⟨n - 1, by omega⟩ : ℤ) - 2 * (r : ℤ) - 2 =
        (p ⟨n - 1, by omega⟩ : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    simpa [Function.iterate_succ_apply'] using hstep

private lemma ladder_sPlus {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v0 : EuclideanSpace ℂ (Qubits n)} (hv0 : v0 ∈ pathSpace p (p ⟨n - 1, by omega⟩)) :
    ∀ r : ℕ, Matrix.toEuclideanLin (sPlus n) ((Matrix.toEuclideanLin (sMinus n))^[r + 1] v0) =
      (((r + 1 : ℕ) : ℂ) * ((p ⟨n - 1, by omega⟩ : ℂ) - (r : ℂ))) •
        (Matrix.toEuclideanLin (sMinus n))^[r] v0 := by
  set j2 : ℕ := p ⟨n - 1, by omega⟩
  have hcomm : sPlus n * sMinus n = sMinus n * sPlus n + (2 : ℂ) • sz n :=
    sub_eq_iff_eq_add'.mp (sPlus_mul_sMinus_sub n)
  intro r
  induction r with
  | zero =>
    have hsp : Matrix.toEuclideanLin (sPlus n) v0 = 0 := sPlus_eq_zero_of_highest hn hv0
    have hsz : Matrix.toEuclideanLin (sz n) v0 = ((j2 : ℂ) / 2) • v0 := by
      simpa [j2] using (mem_pathSpace_iff.mp hv0).2
    rw [Function.iterate_one, Function.iterate_zero_apply, toEuclideanLin_mul_apply, hcomm,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ← toEuclideanLin_mul_apply,
      hsp, map_zero, zero_add, hsz, smul_smul]
    congr 1; push_cast; ring
  | succ r ih =>
    have hsz : Matrix.toEuclideanLin (sz n) ((Matrix.toEuclideanLin (sMinus n))^[r + 1] v0) =
        ((((j2 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) : ℂ) / 2) •
          (Matrix.toEuclideanLin (sMinus n))^[r + 1] v0 := by
      simpa [j2] using (mem_pathSpace_iff.mp (ladder_mem hn hv0 (r + 1))).2
    rw [Function.iterate_succ_apply' (Matrix.toEuclideanLin (sMinus n)) (r + 1),
      toEuclideanLin_mul_apply, hcomm, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, ← toEuclideanLin_mul_apply, ih, map_smul, hsz, smul_smul]
    have hstep : Matrix.toEuclideanLin (sMinus n) ((Matrix.toEuclideanLin (sMinus n))^[r] v0) =
        (Matrix.toEuclideanLin (sMinus n))^[r + 1] v0 :=
      (Function.iterate_succ_apply' _ r v0).symm
    rw [hstep, ← add_smul]
    congr 1; push_cast; ring

private lemma ladder_ne_zero {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v0 : EuclideanSpace ℂ (Qubits n)} (hv0 : v0 ∈ pathSpace p (p ⟨n - 1, by omega⟩))
    (hne : v0 ≠ 0) :
    ∀ r : ℕ, r ≤ p ⟨n - 1, by omega⟩ →
      (Matrix.toEuclideanLin (sMinus n))^[r] v0 ≠ 0 := by
  intro r hr
  induction r with
  | zero => simpa using hne
  | succ r ih =>
    have hprev := ih (by omega)
    intro hzero
    have h1 := ladder_sPlus hn hv0 r
    rw [hzero, map_zero] at h1
    have hc : (((r + 1 : ℕ) : ℂ) * ((p ⟨n - 1, by omega⟩ : ℂ) - (r : ℂ))) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) ?_
      intro hsub
      have heq : p ⟨n - 1, by omega⟩ = r := Nat.cast_injective (sub_eq_zero.mp hsub)
      omega
    exact hprev ((smul_eq_zero.mp h1.symm).resolve_left hc)

/-! ### Part 4: Appending the last qubit via `embed` -/

private def snocBits {n : ℕ} (z : Qubits n) (b : Bool) : Qubits (n + 1) :=
  Fin.snoc (α := fun _ => Bool) z b

private lemma snocBits_last {n : ℕ} (z : Qubits n) (b : Bool) :
    snocBits z b (Fin.last n) = b := by simp [snocBits]

private lemma snocBits_castSucc {n : ℕ} (z : Qubits n) (b : Bool) (i : Fin n) :
    snocBits z b i.castSucc = z i := by simp [snocBits]

private lemma init_snocBits {n : ℕ} (z : Qubits n) (b : Bool) :
    Fin.init (snocBits z b) = z := by
  ext i; simp [Fin.init, snocBits_castSucc]

private lemma snocBits_init_self {n : ℕ} (x : Qubits (n + 1)) :
    snocBits (Fin.init x) (x (Fin.last n)) = x := Fin.snoc_init_self x

private noncomputable def embed {n : ℕ} (b : Bool) :
    EuclideanSpace ℂ (Qubits n) →ₗ[ℂ] EuclideanSpace ℂ (Qubits (n + 1)) where
  toFun ψ := WithLp.toLp 2 (fun x : Qubits (n + 1) =>
    if x (Fin.last n) = b then ψ (Fin.init x) else 0)
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by ext x; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private lemma embed_apply {n : ℕ} (b : Bool) (ψ : EuclideanSpace ℂ (Qubits n)) (x : Qubits (n + 1)) :
    embed b ψ x = if x (Fin.last n) = b then ψ (Fin.init x) else 0 := rfl

private lemma embed_ne_zero_of_ne_zero {n : ℕ} (b : Bool) {ψ : EuclideanSpace ℂ (Qubits n)}
    (hψ : ψ ≠ 0) : embed b ψ ≠ 0 := by
  intro h
  apply hψ
  ext y
  have hx := congrArg (fun v : EuclideanSpace ℂ (Qubits (n + 1)) => v (snocBits y b)) h
  simp only [embed_apply, snocBits_last, ↓reduceIte, init_snocBits, PiLp.zero_apply] at hx
  exact hx

private lemma embed_add_ne_zero_of_true_ne_zero {n : ℕ}
    (ψ₀ ψ₁ : EuclideanSpace ℂ (Qubits n)) (h₁ : ψ₁ ≠ 0) :
    embed false ψ₀ + embed true ψ₁ ≠ 0 := by
  intro h
  apply h₁
  ext y
  have hx := congrArg (fun v : EuclideanSpace ℂ (Qubits (n + 1)) => v (snocBits y true)) h
  simp only [PiLp.add_apply, embed_apply, snocBits_last, Bool.true_eq_false, ↓reduceIte,
    init_snocBits, zero_add, PiLp.zero_apply] at hx
  exact hx

private lemma snoc_sum {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Qubits (n + 1) → M) :
    ∑ y : Qubits (n + 1), f y =
      (∑ z : Qubits n, f (snocBits z false)) + (∑ z : Qubits n, f (snocBits z true)) := by
  let e : Qubits n × Bool ≃ Qubits (n + 1) :=
    { toFun := fun p => snocBits p.1 p.2
      invFun := fun x => (Fin.init x, x (Fin.last n))
      left_inv := fun ⟨z, b⟩ => by simp [init_snocBits, snocBits_last]
      right_inv := fun x => snocBits_init_self x }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
  rfl

private lemma onWire_castSucc_embed {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (b : Bool)
    (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (onWire i.castSucc A) (embed b ψ) =
      embed b (Matrix.toEuclideanLin (onWire i A) ψ) := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onWire, Matrix.of_apply,
    embed_apply]
  rw [snoc_sum]
  have hterm : ∀ (c : Bool) (z : Qubits n),
      (if ∀ k : Fin (n + 1), k ≠ i.castSucc → x k = snocBits z c k then
        A (x i.castSucc) (snocBits z c i.castSucc) else 0) *
      (if snocBits z c (Fin.last n) = b then ψ (Fin.init (snocBits z c)) else 0) =
      if c = b ∧ x (Fin.last n) = b then
        (if ∀ k : Fin n, k ≠ i → Fin.init x k = z k then A (Fin.init x i) (z i) else 0) * ψ z
      else 0 := by
    intro c z
    simp only [snocBits_last, init_snocBits, snocBits_castSucc]
    have hi_ne : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    have hiff : (∀ k : Fin (n + 1), k ≠ i.castSucc → x k = snocBits z c k) ↔
        (x (Fin.last n) = c ∧ ∀ k : Fin n, k ≠ i → Fin.init x k = z k) := by
      constructor
      · intro h
        refine ⟨by simpa [snocBits_last] using h (Fin.last n) hi_ne, fun k hk => ?_⟩
        have hkc : k.castSucc ≠ i.castSucc := fun heq => hk (Fin.castSucc_injective n heq)
        simpa [Fin.init, snocBits_castSucc] using h k.castSucc hkc
      · rintro ⟨hlast, hinit⟩ k hk
        revert hk
        refine Fin.lastCases ?_ (fun j => ?_) k
        · intro _; simpa [snocBits_last] using hlast
        · intro hj
          have hji : j ≠ i := fun heq => hj (congrArg Fin.castSucc heq)
          simpa [Fin.init, snocBits_castSucc] using hinit j hji
    by_cases hcb : c = b
    · subst hcb
      by_cases hxb : x (Fin.last n) = c
      · by_cases hrest : ∀ k : Fin n, k ≠ i → Fin.init x k = z k
        · rw [if_pos (hiff.mpr ⟨hxb, hrest⟩), if_pos rfl, if_pos ⟨rfl, hxb⟩, if_pos hrest]
          rfl
        · rw [if_neg (fun h => hrest (hiff.mp h).2), zero_mul, if_pos ⟨rfl, hxb⟩, if_neg hrest,
            zero_mul]
      · simp [hiff, hxb]
    · simp [hcb]
  simp_rw [hterm]
  cases b <;> by_cases hxb : x (Fin.last n) = false <;> simp [hxb]

private lemma onWire_last_embed {n : ℕ} (A : Matrix Bool Bool ℂ) (b : Bool)
    (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (onWire (Fin.last n) A) (embed b ψ) =
      A false b • embed false ψ + A true b • embed true ψ := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onWire, Matrix.of_apply,
    PiLp.add_apply, PiLp.smul_apply, embed_apply, smul_eq_mul]
  rw [snoc_sum]
  have hterm : ∀ (c : Bool) (z : Qubits n),
      (if ∀ k : Fin (n + 1), k ≠ Fin.last n → x k = snocBits z c k then
        A (x (Fin.last n)) (snocBits z c (Fin.last n)) else 0) *
      (if snocBits z c (Fin.last n) = b then ψ (Fin.init (snocBits z c)) else 0) =
      if c = b ∧ z = Fin.init x then A (x (Fin.last n)) b * ψ (Fin.init x) else 0 := by
    intro c z
    simp only [snocBits_last, init_snocBits]
    have hiff : (∀ k : Fin (n + 1), k ≠ Fin.last n → x k = snocBits z c k) ↔ z = Fin.init x := by
      constructor
      · intro h; ext j
        have hj := h j.castSucc (Fin.castSucc_lt_last j).ne
        simpa [Fin.init, snocBits_castSucc] using hj.symm
      · intro hz k hk
        refine Fin.lastCases (fun h => absurd rfl h) (fun j _ => ?_) k hk
        simpa [Fin.init, snocBits_castSucc, hz]
    by_cases hcb : c = b
    · subst hcb
      by_cases hz : z = Fin.init x
      · rw [if_pos (hiff.mpr hz), if_pos rfl, if_pos ⟨rfl, hz⟩, hz]
      · rw [if_neg (mt hiff.mp hz), zero_mul, if_neg (fun h => hz h.2)]
    · simp [hcb]
  simp_rw [hterm]
  cases b <;> cases hx : x (Fin.last n) <;> simp

private lemma partialS_embed_le {n k : ℕ} (hkn : k ≤ n) (α : Fin 3) (b : Bool)
    (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (partialS (n + 1) k α) (embed b ψ) =
      embed b (Matrix.toEuclideanLin (partialS n k α) ψ) := by
  unfold partialS
  simp only [map_sum, LinearMap.sum_apply]
  have hmap : Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k) =
      (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨⟨(i : ℕ), lt_of_lt_of_le hi hkn⟩, hi, Fin.ext rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  rw [hmap, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun i _ => onWire_castSucc_embed i (pauli α) b ψ

private lemma partialCasimir_embed_le {n k : ℕ} (hkn : k ≤ n) (b : Bool)
    (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (partialCasimir (n + 1) k) (embed b ψ) =
      embed b (Matrix.toEuclideanLin (partialCasimir n k) ψ) := by
  unfold partialCasimir
  simp only [map_sum, LinearMap.sum_apply, sq, ← toEuclideanLin_mul_apply, map_smul,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [partialS_embed_le hkn α b ψ, partialS_embed_le hkn α b]

private lemma partialS_succ_eq (n : ℕ) (α : Fin 3) :
    partialS (n + 1) (n + 1) α = partialS (n + 1) n α + onWire (Fin.last n) (pauli α) := by
  unfold partialS
  have hfilt1 : Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < n + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  have hfilt2 : Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < n) =
      Finset.univ.erase (Fin.last n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro hi heq; subst heq; simp at hi
    · intro hne; have := i.isLt; have : (i : ℕ) ≠ n := fun h => hne (Fin.ext h); omega
  rw [hfilt1, hfilt2, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

private lemma sz_succ_embed_false {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (sz (n + 1)) (embed false ψ) =
      embed false (Matrix.toEuclideanLin (sz n) ψ + (1 / 2 : ℂ) • ψ) := by
  unfold sz
  rw [partialS_succ_eq, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    partialS_embed_le le_rfl 2 false ψ, onWire_last_embed]
  have h1 : pauli 2 false false = 1 := by simp [pauli, pauliZ]
  have h2 : pauli 2 true false = 0 := by simp [pauli, pauliZ]
  rw [h1, h2, one_smul, zero_smul, add_zero, map_add, map_smul, map_smul, LinearMap.smul_apply,
    map_smul, smul_add]

private lemma sz_succ_embed_true {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (sz (n + 1)) (embed true ψ) =
      embed true (Matrix.toEuclideanLin (sz n) ψ - (1 / 2 : ℂ) • ψ) := by
  unfold sz
  rw [partialS_succ_eq, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    partialS_embed_le le_rfl 2 true ψ, onWire_last_embed]
  have h1 : pauli 2 false true = 0 := by simp [pauli, pauliZ]
  have h2 : pauli 2 true true = -1 := by simp [pauli, pauliZ]
  rw [h1, h2, zero_smul, zero_add, neg_one_smul, map_sub, map_smul, map_smul, LinearMap.smul_apply,
    map_smul, smul_add, smul_neg, sub_eq_add_neg]

private lemma partialCasimir_succ_eq (n : ℕ) :
    partialCasimir (n + 1) (n + 1) =
      partialCasimir (n + 1) n + (3 / 4 : ℂ) • 1 +
      (1 / 2 : ℂ) • ∑ α : Fin 3, partialS (n + 1) n α * onWire (Fin.last n) (pauli α) := by
  have hcomm : ∀ α : Fin 3, Commute (partialS (n + 1) n α) (onWire (Fin.last n) (pauli α)) := by
    intro α
    unfold partialS
    refine Commute.sum_left _ _ _ fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : i ≠ Fin.last n := fun h => by subst h; simp at hi
    exact onWire_commute_of_ne hne (pauli α) (pauli α)
  have hlast_sq : ∀ α : Fin 3, onWire (Fin.last n) (pauli α) ^ 2 = 1 := by
    intro α
    rw [sq, onWire_mul_same]
    have hp : pauli α * pauli α = 1 := by
      fin_cases α <;>
      · ext a b; cases a <;> cases b <;>
          simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply]
    rw [hp]
    ext x y
    simp only [onWire, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hoff : ∀ k, k ≠ Fin.last n → x k = y k
      · have hne : x (Fin.last n) ≠ y (Fin.last n) := by
          intro h; apply hxy; ext k
          by_cases hk : k = Fin.last n
          · subst hk; exact h
          · exact hoff k hk
        simp [hxy, hne]
      · simp [hxy, hoff]
  unfold partialCasimir
  have hterm : ∀ α : Fin 3,
      ((1 / 2 : ℂ) • partialS (n + 1) (n + 1) α) ^ 2 =
      ((1 / 2 : ℂ) • partialS (n + 1) n α) ^ 2 + (1 / 4 : ℂ) • 1 +
      (1 / 2 : ℂ) • (partialS (n + 1) n α * onWire (Fin.last n) (pauli α)) := by
    intro α
    rw [partialS_succ_eq]
    set A := partialS (n + 1) n α
    set B := onWire (Fin.last n) (pauli α)
    have hAB : B * A = A * B := (hcomm α).eq.symm
    have hB2 : B * B = 1 := by simpa [sq] using hlast_sq α
    rw [sq, smul_mul_smul_comm, sq, smul_mul_smul_comm]
    have hq : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
    rw [hq, add_mul, mul_add, mul_add, hAB, hB2, smul_add, smul_add, smul_add]
    have h2 : (1 / 4 : ℂ) • (A * B) + (1 / 4 : ℂ) • (A * B) = (1 / 2 : ℂ) • (A * B) := by
      rw [← add_smul]; congr 1; norm_num
    rw [← h2]
    abel
  simp_rw [hterm, Finset.sum_add_distrib]
  have h34 : (∑ _α : Fin 3, (1 / 4 : ℂ) • (1 : Matrix (Qubits (n + 1)) (Qubits (n + 1)) ℂ)) =
      (3 / 4 : ℂ) • 1 := by
    rw [Fin.sum_univ_three, ← add_smul, ← add_smul]; congr 1; norm_num
  rw [h34, ← Finset.smul_sum]

private lemma partialCasimir_succ_embed_false {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (partialCasimir (n + 1) (n + 1)) (embed false ψ) =
      embed false (Matrix.toEuclideanLin (partialCasimir n n) ψ + (3 / 4 : ℂ) • ψ +
        Matrix.toEuclideanLin (sz n) ψ) +
      embed true (Matrix.toEuclideanLin (sPlus n) ψ) := by
  rw [partialCasimir_succ_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, partialCasimir_embed_le le_rfl false ψ, Fin.sum_univ_three,
    ← toEuclideanLin_mul_apply]
  have h0 : Matrix.toEuclideanLin (onWire (Fin.last n) (pauli 0)) (embed false ψ) = embed true ψ := by
    rw [onWire_last_embed]; simp [pauli, pauliX]
  have h1 : Matrix.toEuclideanLin (onWire (Fin.last n) (pauli 1)) (embed false ψ) =
      Complex.I • embed true ψ := by
    rw [onWire_last_embed]; simp [pauli, pauliY]
  have h2 : Matrix.toEuclideanLin (onWire (Fin.last n) (pauli 2)) (embed false ψ) =
      embed false ψ := by
    rw [onWire_last_embed]; simp [pauli, pauliZ]
  rw [h0, h1, h2, map_smul,
    partialS_embed_le le_rfl 0 true ψ, partialS_embed_le le_rfl 1 true ψ,
    partialS_embed_le le_rfl 2 false ψ]
  simp only [sz, sPlus, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
  abel

private lemma partialCasimir_succ_embed_true {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin (partialCasimir (n + 1) (n + 1)) (embed true ψ) =
      embed true (Matrix.toEuclideanLin (partialCasimir n n) ψ + (3 / 4 : ℂ) • ψ -
        Matrix.toEuclideanLin (sz n) ψ) +
      embed false (Matrix.toEuclideanLin (sMinus n) ψ) := by
  rw [partialCasimir_succ_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, partialCasimir_embed_le le_rfl true ψ, Fin.sum_univ_three,
    ← toEuclideanLin_mul_apply]
  have h0 : Matrix.toEuclideanLin (onWire (Fin.last n) (pauli 0)) (embed true ψ) = embed false ψ := by
    rw [onWire_last_embed]; simp [pauli, pauliX]
  have h1 : Matrix.toEuclideanLin (onWire (Fin.last n) (pauli 1)) (embed true ψ) =
      (-Complex.I) • embed false ψ := by
    rw [onWire_last_embed]; simp [pauli, pauliY]
  have h2 : Matrix.toEuclideanLin (onWire (Fin.last n) (pauli 2)) (embed true ψ) =
      -(embed true ψ) := by
    rw [onWire_last_embed]; simp [pauli, pauliZ]
  rw [h0, h1, h2, map_smul, map_neg,
    partialS_embed_le le_rfl 0 false ψ, partialS_embed_le le_rfl 1 false ψ,
    partialS_embed_le le_rfl 2 true ψ]
  simp only [sz, sMinus, map_sub, map_add, map_smul, map_neg, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_add, smul_sub, smul_neg,
    neg_smul, sub_eq_add_neg]
  abel

/-! ### Part 5: Existence of a nonzero highest-weight vector for every path -/

private lemma exists_highest_weight_ne_zero :
    ∀ (n : ℕ) (hn : 1 ≤ n), ∀ p : Fin n → ℕ, IsPath p →
      ∃ v ∈ pathSpace p (p ⟨n - 1, by omega⟩), v ≠ 0 := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih =>
    cases m with
    | zero =>
      intro p hp
      have hp0 : p ⟨0, by omega⟩ = 1 := hp.1 (by omega)
      refine ⟨ket (fun _ : Fin 1 => false), ?_, ?_⟩
      · rw [mem_pathSpace_iff]
        refine ⟨fun k => ?_, ?_⟩
        · fin_cases k
          have hcas1 : partialCasimir 1 1 = (3 / 4 : ℂ) • 1 := by
            unfold partialCasimir partialS
            have hfilt : Finset.univ.filter (fun i : Fin 1 => (i : ℕ) < 1) = {0} := by
              ext i; fin_cases i; simp
            rw [hfilt, Fin.sum_univ_three]
            simp only [Finset.sum_singleton, sq, smul_mul_smul_comm, onWire_mul_same]
            have hp0sq : pauli 0 * pauli 0 = 1 := by
              ext a b; cases a <;> cases b <;> simp [pauli, pauliX, Matrix.mul_apply]
            have hp1sq : pauli 1 * pauli 1 = 1 := by
              ext a b; cases a <;> cases b <;> simp [pauli, pauliY, Matrix.mul_apply]
            have hp2sq : pauli 2 * pauli 2 = 1 := by
              ext a b; cases a <;> cases b <;> simp [pauli, pauliZ, Matrix.mul_apply]
            rw [hp0sq, hp1sq, hp2sq]
            have hone : onWire (0 : Fin 1) (1 : Matrix Bool Bool ℂ) = 1 := by
              ext x y
              simp only [onWire, Matrix.of_apply, Matrix.one_apply]
              by_cases hxy : x = y
              · subst hxy; simp
              · have hne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by fin_cases i; exact h)
                simp [hxy, hne]
            rw [hone, ← add_smul, ← add_smul]
            congr 1; norm_num
          change Matrix.toEuclideanLin (partialCasimir 1 1) _ = (((p ⟨0, by omega⟩ : ℂ) / 2) *
            ((p ⟨0, by omega⟩ : ℂ) / 2 + 1)) • _
          rw [hp0, hcas1, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
          congr 1; norm_num
        · rw [hp0]
          ext x
          simp only [sz, map_smul, LinearMap.smul_apply, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, partialS, onWire, ket, PiLp.smul_apply, smul_eq_mul]
          have hfilt : Finset.univ.filter (fun i : Fin 1 => (i : ℕ) < 1) = {0} := by
            ext i; fin_cases i; simp
          rw [hfilt, Finset.sum_singleton]
          rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
          · by_cases hx : x = fun _ => false
            · subst hx; simp [pauli, pauliZ]
            · have hx0 : x 0 = true := by
                cases h : x 0
                · exfalso; apply hx; ext i; fin_cases i; exact h
                · rfl
              simp [hx, hx0, pauli, pauliZ]
          · intro y _ hy
            simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro h
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Qubits 1) => v (fun _ => false)) h
        simp [ket] at h0
    | succ k =>
      set n := k + 1
      change ∀ (p : Fin (n + 1) → ℕ), IsPath p →
        ∃ v ∈ pathSpace p (p ⟨n + 1 - 1, by omega⟩), v ≠ 0
      intro p hp
      let pPrev : Fin n → ℕ := Fin.init p
      have hpPrev : IsPath pPrev := by
        refine ⟨fun h0 => by simpa [pPrev, Fin.init] using hp.1 (by omega), fun j hj => ?_⟩
        have hstep := hp.2 j.castSucc (by simp)
        simpa [pPrev, Fin.init] using hstep
      obtain ⟨v0, hv0_mem, hv0_ne⟩ := ih (by omega) pPrev hpPrev
      set j2 : ℕ := pPrev ⟨n - 1, by omega⟩
      have hv0_iff := mem_pathSpace_iff.mp hv0_mem
      have hcas_v0 : Matrix.toEuclideanLin (partialCasimir n n) v0 =
          (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v0 := by
        have hk' := hv0_iff.1 ⟨n - 1, by omega⟩
        have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
        rwa [hn1] at hk'
      have hsz_v0 : Matrix.toEuclideanLin (sz n) v0 = ((j2 : ℂ) / 2) • v0 := by
        simpa [j2] using hv0_iff.2
      have hstep_last : p (Fin.last n) = j2 + 1 ∨ p (Fin.last n) + 1 = j2 := by
        have h := hp.2 ⟨n - 1, by omega⟩ (by simp [n])
        have h1 : (⟨(⟨n - 1, by omega⟩ : Fin (n + 1)) + 1, by simp [n]⟩ : Fin (n + 1)) =
            Fin.last n := Fin.ext (by simp [n])
        have h2 : p ⟨n - 1, by omega⟩ = j2 := rfl
        rwa [h1, h2] at h
      have hlast_idx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hlast_idx]
      rcases hstep_last with hup | hdown
      · -- Step up: `p (Fin.last n) = j2 + 1`, take `embed false v0`
        refine ⟨embed false v0, ?_, embed_ne_zero_of_ne_zero false hv0_ne⟩
        rw [mem_pathSpace_iff]
        refine ⟨fun idx => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) idx
          · simp only [Fin.val_last, hup]
            rw [partialCasimir_succ_embed_false, hcas_v0, hsz_v0,
              sPlus_eq_zero_of_highest (by omega) hv0_mem, map_zero, add_zero, ← add_smul,
              ← add_smul, map_smul]
            congr 1; push_cast; ring
          · have hjlt : (j : ℕ) + 1 ≤ n := by omega
            change Matrix.toEuclideanLin (partialCasimir (n + 1) ((j : ℕ) + 1)) (embed false v0) =
              (((pPrev j : ℂ) / 2) * ((pPrev j : ℂ) / 2 + 1)) • embed false v0
            rw [partialCasimir_embed_le hjlt false v0, hv0_iff.1 j, map_smul]
        · rw [hup, sz_succ_embed_false, hsz_v0, ← add_smul, map_smul]
          congr 1; push_cast; ring
      · -- Step down: `p (Fin.last n) + 1 = j2`, take `embed false (s_- v0) - j2 • embed true v0`
        have hj2_pos : 1 ≤ j2 := by omega
        set v1 := Matrix.toEuclideanLin (sMinus n) v0
        have hv1_mem : v1 ∈ pathSpace pPrev ((j2 : ℤ) - 2) := sMinus_mem_pathSpace hv0_mem
        have hv1_iff := mem_pathSpace_iff.mp hv1_mem
        have hcas_v1 : Matrix.toEuclideanLin (partialCasimir n n) v1 =
            (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v1 := by
          have hk' := hv1_iff.1 ⟨n - 1, by omega⟩
          have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
          rwa [hn1] at hk'
        have hsz_v1 : Matrix.toEuclideanLin (sz n) v1 = ((((j2 : ℤ) - 2 : ℤ) : ℂ) / 2) • v1 :=
          hv1_iff.2
        have hsp_v1 : Matrix.toEuclideanLin (sPlus n) v1 = (j2 : ℂ) • v0 := by
          have h := ladder_sPlus (by omega) hv0_mem 0
          simpa [v1, j2] using h
        let w : EuclideanSpace ℂ (Qubits (n + 1)) :=
          embed false v1 + embed true ((-(j2 : ℂ)) • v0)
        have hw_ne : w ≠ 0 := by
          refine embed_add_ne_zero_of_true_ne_zero v1 ((-(j2 : ℂ)) • v0) ?_
          exact smul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hv0_ne
        refine ⟨w, ?_, hw_ne⟩
        rw [mem_pathSpace_iff]
        refine ⟨fun idx => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) idx
          · simp only [Fin.val_last]
            have hp_cast : (p (Fin.last n) : ℂ) = (j2 : ℂ) - 1 := by
              have : (p (Fin.last n) : ℂ) + 1 = (j2 : ℂ) := by exact_mod_cast hdown
              linear_combination this
            rw [hp_cast]
            simp only [w, map_add, map_smul, partialCasimir_succ_embed_false,
              partialCasimir_succ_embed_true, hcas_v1, hsz_v1, hsp_v1, hcas_v0, hsz_v0]
            simp only [← add_smul, ← sub_smul, map_smul, smul_add, smul_smul]
            have hc1 : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 +
                ((((j2 : ℤ) - 2 : ℤ) : ℂ) / 2) + (-(j2 : ℂ))) =
                (((j2 : ℂ) - 1) / 2) * (((j2 : ℂ) - 1) / 2 + 1) := by push_cast; ring
            have hc2 : (j2 : ℂ) + (-(j2 : ℂ)) * (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) +
                3 / 4 - (j2 : ℂ) / 2) =
                (((j2 : ℂ) - 1) / 2) * (((j2 : ℂ) - 1) / 2 + 1) * (-(j2 : ℂ)) := by ring
            have hrearr :
                (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 +
                  ((((j2 : ℤ) - 2 : ℤ) : ℂ) / 2)) • embed false v1 +
                (j2 : ℂ) • embed true v0 +
                ((-(j2 : ℂ)) * (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 - (j2 : ℂ) / 2)) •
                  embed true v0 +
                (-(j2 : ℂ)) • embed false v1 =
                ((((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 +
                  ((((j2 : ℤ) - 2 : ℤ) : ℂ) / 2) + (-(j2 : ℂ)))) • embed false v1 +
                ((j2 : ℂ) + (-(j2 : ℂ)) * (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) +
                  3 / 4 - (j2 : ℂ) / 2)) • embed true v0 := by
              module
            calc (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 +
                    ((((j2 : ℤ) - 2 : ℤ) : ℂ) / 2)) • embed false v1 +
                  (j2 : ℂ) • embed true v0 +
                  (((-(j2 : ℂ)) * (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 - (j2 : ℂ) / 2)) •
                    embed true v0 + (-(j2 : ℂ)) • embed false v1)
                = (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 +
                    ((((j2 : ℤ) - 2 : ℤ) : ℂ) / 2)) • embed false v1 +
                  (j2 : ℂ) • embed true v0 +
                  ((-(j2 : ℂ)) * (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) + 3 / 4 - (j2 : ℂ) / 2)) •
                    embed true v0 + (-(j2 : ℂ)) • embed false v1 := by abel
              _ = _ := by rw [hrearr, hc1, hc2]
          · have hjlt : (j : ℕ) + 1 ≤ n := by omega
            change Matrix.toEuclideanLin (partialCasimir (n + 1) ((j : ℕ) + 1)) w =
              (((pPrev j : ℂ) / 2) * ((pPrev j : ℂ) / 2 + 1)) • w
            simp only [w, map_add, partialCasimir_embed_le hjlt, hv1_iff.1 j, map_smul,
              hv0_iff.1 j, smul_add]
            congr 1; rw [smul_comm]
        · have hp_cast : ((p (Fin.last n) : ℤ) : ℂ) = (j2 : ℂ) - 1 := by
            have : (p (Fin.last n) : ℂ) + 1 = (j2 : ℂ) := by exact_mod_cast hdown
            simpa using show (p (Fin.last n) : ℂ) = (j2 : ℂ) - 1 by linear_combination this
          rw [hp_cast]
          simp only [w, map_add, map_smul, sz_succ_embed_false, sz_succ_embed_true, hsz_v1, hsz_v0,
            ← add_smul, ← sub_smul, smul_add, smul_smul]
          congr 1
          · congr 1; push_cast; ring
          · congr 1; ring

/-! ### Part 6: Counting valid `(path, m2)` pairs and dimension saturation -/

private def snocPath {n : ℕ} (q : Fin n → ℕ) (v : ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) q v

private lemma snocPath_last {n : ℕ} (q : Fin n → ℕ) (v : ℕ) :
    snocPath q v (Fin.last n) = v := by simp [snocPath]

private lemma snocPath_castSucc {n : ℕ} (q : Fin n → ℕ) (v : ℕ) (i : Fin n) :
    snocPath q v i.castSucc = q i := by simp [snocPath]

private lemma init_snocPath {n : ℕ} (q : Fin n → ℕ) (v : ℕ) :
    Fin.init (snocPath q v) = q := by
  ext i; simp [Fin.init, snocPath_castSucc]

private lemma isPath_le {n : ℕ} {p : Fin n → ℕ} (hp : IsPath p) :
    ∀ k : Fin n, p k ≤ (k : ℕ) + 1 := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 := hp.1 (by omega)
    dsimp; omega
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := hp.2 ⟨k, by omega⟩ hk
    dsimp at hprev hstep ⊢
    rcases hstep with h1 | h2 <;> omega

private noncomputable def validPaths (n : ℕ) : Finset (Fin n → ℕ) :=
  letI := Classical.decPred (IsPath (n := n))
  (Fintype.piFinset (fun _ : Fin n => Finset.range (n + 1))).filter IsPath

private lemma mem_validPaths {n : ℕ} {p : Fin n → ℕ} :
    p ∈ validPaths n ↔ IsPath p := by
  classical
  unfold validPaths
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hp k
  have := isPath_le hp k
  omega

private def legalMs (j2 : ℕ) : Finset ℤ :=
  (Finset.range (j2 + 1)).image (fun r : ℕ => (j2 : ℤ) - 2 * (r : ℤ))

private lemma card_legalMs (j2 : ℕ) : (legalMs j2).card = j2 + 1 := by
  unfold legalMs
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (j2 + 1)
  · intro a b hab
    have : (a : ℤ) = (b : ℤ) := by linarith
    exact Int.ofNat.inj this

private lemma mem_legalMs {j2 : ℕ} {m2 : ℤ} : m2 ∈ legalMs j2 ↔ LegalM j2 m2 := by
  simp only [legalMs, Finset.mem_image, Finset.mem_range, LegalM]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, ⟨r, by ring⟩⟩
    rw [abs_le]
    omega
  · rintro ⟨habs, ⟨k, hk⟩⟩
    rw [abs_le] at habs
    have hk0 : 0 ≤ k := by omega
    refine ⟨k.toNat, ?_, ?_⟩ <;> omega

private lemma isPath_snocPath_iff {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℕ) (v : ℕ) :
    IsPath (snocPath q v) ↔ IsPath q ∧ (v = q ⟨n - 1, by omega⟩ + 1 ∨ v + 1 = q ⟨n - 1, by omega⟩) := by
  constructor
  · intro hp
    refine ⟨⟨fun h0 => ?_, fun j hj => ?_⟩, ?_⟩
    · have h0' := hp.1 (by omega)
      have hcast : (⟨0, by omega⟩ : Fin (n + 1)) = (⟨0, h0⟩ : Fin n).castSucc := rfl
      rw [hcast, snocPath_castSucc] at h0'
      exact h0'
    · have h1 := hp.2 j.castSucc (by simp)
      have hc1 : (⟨(j.castSucc : ℕ) + 1, by simp⟩ : Fin (n + 1)) =
          (⟨(j : ℕ) + 1, hj⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hc1, snocPath_castSucc, snocPath_castSucc] at h1
      exact h1
    · have h := hp.2 ⟨n - 1, by omega⟩ (by dsimp; omega)
      have h1 : (⟨(⟨n - 1, by omega⟩ : Fin (n + 1)).1 + 1, by dsimp; omega⟩ : Fin (n + 1)) =
          Fin.last n := Fin.ext (by dsimp; omega)
      have h2 : (⟨n - 1, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).castSucc := rfl
      have hs1 : snocPath q v ⟨(⟨n - 1, by omega⟩ : Fin (n + 1)).1 + 1, by dsimp; omega⟩ = v := by
        rw [h1, snocPath_last]
      have hs2 : snocPath q v ⟨n - 1, by omega⟩ = q ⟨n - 1, by omega⟩ := by
        rw [h2, snocPath_castSucc]
      rwa [hs1, hs2] at h
  · rintro ⟨hq, hv⟩
    refine ⟨fun h0 => ?_, fun idx hidx => ?_⟩
    · have hcast : (⟨0, h0⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
      rw [hcast, snocPath_castSucc]
      exact hq.1 (by omega)
    · by_cases hlt : (idx : ℕ) + 1 < n
      · have hs1 : snocPath q v idx = q ⟨(idx : ℕ), by omega⟩ := by
          have h1 : idx = (⟨(idx : ℕ), by omega⟩ : Fin n).castSucc := Fin.ext rfl
          conv_lhs => rw [h1]
          exact snocPath_castSucc q v _
        have hs2 : snocPath q v ⟨(idx : ℕ) + 1, hidx⟩ = q ⟨(idx : ℕ) + 1, hlt⟩ := by
          have h2 : (⟨(idx : ℕ) + 1, hidx⟩ : Fin (n + 1)) =
              (⟨(idx : ℕ) + 1, hlt⟩ : Fin n).castSucc := Fin.ext rfl
          rw [h2, snocPath_castSucc]
        rw [hs1, hs2]
        exact hq.2 ⟨(idx : ℕ), by omega⟩ hlt
      · have hidx_eq : (idx : ℕ) = n - 1 := by omega
        have hs1 : snocPath q v idx = q ⟨n - 1, by omega⟩ := by
          have h1 : idx = (⟨n - 1, by omega⟩ : Fin n).castSucc := Fin.ext (by simp [hidx_eq])
          conv_lhs => rw [h1]
          exact snocPath_castSucc q v _
        have hs2 : snocPath q v ⟨(idx : ℕ) + 1, hidx⟩ = v := by
          have h2 : (⟨(idx : ℕ) + 1, hidx⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext (by simp [hidx_eq]; omega)
          rw [h2, snocPath_last]
        rw [hs1, hs2]
        exact hv

private lemma sum_validPaths_deg :
    ∀ n : ℕ, (hn : 1 ≤ n) →
      ∑ p ∈ validPaths n, (p ⟨n - 1, by omega⟩ + 1) = 2 ^ n := by
  classical
  intro n hn
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih =>
    cases m with
    | zero =>
      have huniq : validPaths 1 = {fun _ => 1} := by
        ext p
        rw [mem_validPaths, Finset.mem_singleton]
        constructor
        · intro hp; ext i; fin_cases i; exact hp.1 (by omega)
        · rintro rfl; exact ⟨fun _ => rfl, fun k hk => by omega⟩
      rw [huniq, Finset.sum_singleton]
      norm_num
    | succ k =>
      set n := k + 1
      have hmaps : ∀ p ∈ validPaths (n + 1), Fin.init p ∈ validPaths n := by
        intro p hp
        rw [mem_validPaths] at hp ⊢
        have hsn : p = snocPath (Fin.init p) (p (Fin.last n)) := (Fin.snoc_init_self p).symm
        rw [hsn, isPath_snocPath_iff (by omega)] at hp
        exact hp.1
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber : ∀ q ∈ validPaths n,
          ∑ p ∈ (validPaths (n + 1)).filter (fun p => Fin.init p = q),
            (p ⟨n + 1 - 1, by omega⟩ + 1) =
          2 * (q ⟨n - 1, by omega⟩ + 1) := by
        intro q hq
        rw [mem_validPaths] at hq
        set j2 := q ⟨n - 1, by omega⟩
        have hlast_idx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
        by_cases hj0 : j2 = 0
        · have hset : (validPaths (n + 1)).filter (fun p => Fin.init p = q) = {snocPath q 1} := by
            ext p
            simp only [Finset.mem_filter, mem_validPaths, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hinit⟩
              have hsn : p = snocPath q (p (Fin.last n)) := by
                rw [← hinit]; exact (Fin.snoc_init_self p).symm
              rw [hsn, isPath_snocPath_iff (by omega)] at hp
              have hv : p (Fin.last n) = 1 := by omega
              rw [hsn, hv]
            · rintro rfl
              rw [isPath_snocPath_iff (by omega)]
              exact ⟨⟨hq, Or.inl (by omega)⟩, init_snocPath q 1⟩
          rw [hset, Finset.sum_singleton, hlast_idx, snocPath_last, hj0]
        · have hset : (validPaths (n + 1)).filter (fun p => Fin.init p = q) =
              {snocPath q (j2 + 1), snocPath q (j2 - 1)} := by
            ext p
            simp only [Finset.mem_filter, mem_validPaths, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hinit⟩
              have hsn : p = snocPath q (p (Fin.last n)) := by
                rw [← hinit]; exact (Fin.snoc_init_self p).symm
              rw [hsn, isPath_snocPath_iff (by omega)] at hp
              rcases hp.2 with h1 | h2
              · left; rw [hsn, h1]
              · right; rw [hsn, show p (Fin.last n) = j2 - 1 by omega]
            · rintro (rfl | rfl)
              · rw [isPath_snocPath_iff (by omega)]
                exact ⟨⟨hq, Or.inl rfl⟩, init_snocPath q _⟩
              · rw [isPath_snocPath_iff (by omega)]
                exact ⟨⟨hq, Or.inr (by omega)⟩, init_snocPath q _⟩
          have hne : snocPath q (j2 + 1) ≠ snocPath q (j2 - 1) := by
            intro h
            have h1 := congrFun h (Fin.last n)
            rw [snocPath_last, snocPath_last] at h1
            omega
          rw [hset, Finset.sum_pair hne, hlast_idx, snocPath_last, snocPath_last]
          omega
      rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum, ih (by omega)]
      ring

private lemma finrank_biSup_of_pairwise_orthogonal {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (s : Finset α) (f : α → Submodule ℂ (EuclideanSpace ℂ ι))
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a ⟂ f b) :
    Module.finrank ℂ ↥(⨆ a ∈ s, f a) = ∑ a ∈ s, Module.finrank ℂ ↥(f a) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ x ∈ insert a s, f x) = f a ⊔ ⨆ b ∈ s, f b := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun b (_ : b ∈ s) => f b) x hxs) le_sup_right
      · refine sup_le (le_iSup₂ (f := fun x (_ : x ∈ insert a s) => f x) a (Finset.mem_insert_self a s)) ?_
        refine iSup₂_le fun b hb =>
          le_iSup₂ (f := fun x (_ : x ∈ insert a s) => f x) b (Finset.mem_insert_of_mem hb)
    rw [hsup]
    have hdisj : Disjoint (f a) (⨆ b ∈ s, f b) := by
      have horth_a : f a ⟂ (⨆ b ∈ s, f b) := by
        rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le]
        refine iSup₂_le fun b hb => ?_
        have hba : a ≠ b := fun h => ha (h ▸ hb)
        have h := horth a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hba
        exact Submodule.isOrtho_iff_le.mp h.symm
      exact horth_a.disjoint
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ b ∈ s, f b)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
    rw [hsum, ih (fun x hx y hy hxy =>
      horth x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : Fin n → ℕ, IsPath p → ∀ m2 : ℤ, LegalM (p ⟨n - 1, by omega⟩) m2 →
      Module.finrank ℂ (pathSpace p m2) = 1) ∧
    (∀ p q : Fin n → ℕ, IsPath p → IsPath q → p ≠ q → ∀ m2 : ℤ,
      pathSpace p m2 ⟂ pathSpace q m2) ∧
    (∀ j2 : ℕ, LegalJ n j2 → ∀ m2 : ℤ, LegalM j2 m2 →
      (⨆ (p : Fin n → ℕ) (_ : IsPath p ∧ p ⟨n - 1, by omega⟩ = j2), pathSpace p m2) =
        dfs n j2 m2) := by
  classical
  let S : Finset ((Fin n → ℕ) × ℤ) :=
    (validPaths n).biUnion fun p => (legalMs (p ⟨n - 1, by omega⟩)).image (fun m2 => (p, m2))
  have hmemS : ∀ x : (Fin n → ℕ) × ℤ, x ∈ S ↔ IsPath x.1 ∧ LegalM (x.1 ⟨n - 1, by omega⟩) x.2 := by
    intro ⟨p, m2⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_image, mem_validPaths, mem_legalMs, Prod.mk.injEq]
    constructor
    · rintro ⟨q, hq, m, hm, rfl, rfl⟩; exact ⟨hq, hm⟩
    · rintro ⟨hp, hm⟩; exact ⟨p, hp, m2, hm, rfl, rfl⟩
  have hScard : S.card = 2 ^ n := by
    rw [Finset.card_biUnion]
    · calc ∑ p ∈ validPaths n, ((legalMs (p ⟨n - 1, by omega⟩)).image (fun m2 => (p, m2))).card
          = ∑ p ∈ validPaths n, (legalMs (p ⟨n - 1, by omega⟩)).card := by
            refine Finset.sum_congr rfl fun p _ =>
              Finset.card_image_of_injective _ (fun a b h => by simpa using h)
        _ = ∑ p ∈ validPaths n, (p ⟨n - 1, by omega⟩ + 1) := by
            refine Finset.sum_congr rfl fun p _ => card_legalMs _
        _ = 2 ^ n := sum_validPaths_deg n hn
    · intro p _ q _ hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact hpq (congrArg Prod.fst h).symm
  have hge1 : ∀ x ∈ S, 1 ≤ Module.finrank ℂ ↥(pathSpace x.1 x.2) := by
    intro ⟨p, m2⟩ hx
    have ⟨hp, hm⟩ := (hmemS (p, m2)).mp hx
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := exists_highest_weight_ne_zero n hn p hp
    have hm' := mem_legalMs.mpr hm
    simp only [legalMs, Finset.mem_image, Finset.mem_range] at hm'
    rcases hm' with ⟨r, hr, rfl⟩
    have hvr_mem := ladder_mem hn hv0_mem r
    have hvr_ne := ladder_ne_zero hn hv0_mem hv0_ne r (by omega)
    have hnt : Nontrivial ↥(pathSpace p ((p ⟨n - 1, by omega⟩ : ℤ) - 2 * (r : ℤ))) :=
      ⟨⟨⟨_, hvr_mem⟩, 0, fun h => hvr_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have horthS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pathSpace x.1 x.2 ⟂ pathSpace y.1 y.2 := by
    intro x _ y _ hxy
    refine pathSpace_orthogonal_of_ne ?_
    by_contra h
    push Not at h
    exact hxy (Prod.ext h.1 h.2)
  have hfin_sup : Module.finrank ℂ ↥(⨆ x ∈ S, pathSpace x.1 x.2) =
      ∑ x ∈ S, Module.finrank ℂ ↥(pathSpace x.1 x.2) :=
    finrank_biSup_of_pairwise_orthogonal S (fun x => pathSpace x.1 x.2) horthS
  have hambient : Module.finrank ℂ (EuclideanSpace ℂ (Qubits n)) = 2 ^ n := by
    simp [finrank_euclideanSpace, Fintype.card_pi]
  have hle_amb : ∑ x ∈ S, Module.finrank ℂ ↥(pathSpace x.1 x.2) ≤ 2 ^ n := by
    rw [← hfin_sup, ← hambient]
    exact Submodule.finrank_le _
  have hge_amb : 2 ^ n ≤ ∑ x ∈ S, Module.finrank ℂ ↥(pathSpace x.1 x.2) := by
    calc 2 ^ n = S.card := hScard.symm
      _ = ∑ _x ∈ S, 1 := by simp
      _ ≤ ∑ x ∈ S, Module.finrank ℂ ↥(pathSpace x.1 x.2) := Finset.sum_le_sum hge1
  have hsum_eq : ∑ x ∈ S, Module.finrank ℂ ↥(pathSpace x.1 x.2) = ∑ _x ∈ S, 1 := by
    simp [le_antisymm hle_amb hge_amb, hScard]
  have heq1 : ∀ x ∈ S, Module.finrank ℂ ↥(pathSpace x.1 x.2) = 1 := by
    intro x hx
    by_contra hne
    have hgt : 1 < Module.finrank ℂ ↥(pathSpace x.1 x.2) :=
      lt_of_le_of_ne (hge1 x hx) (Ne.symm hne)
    have hlt : ∑ _y ∈ S, 1 < ∑ y ∈ S, Module.finrank ℂ ↥(pathSpace y.1 y.2) :=
      Finset.sum_lt_sum hge1 ⟨x, hx, hgt⟩
    omega
  have htop : (⨆ x ∈ S, pathSpace x.1 x.2) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hfin_sup, le_antisymm hle_amb hge_amb, hambient]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp m2 hm
    exact heq1 (p, m2) ((hmemS (p, m2)).mpr ⟨hp, hm⟩)
  · intro p q _ _ hpq m2
    exact pathSpace_orthogonal_of_ne (Or.inl hpq)
  · intro j2 _ m2 hm
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p ⟨_, hpend⟩ => ?_
      have h1 : pathSpace p m2 ≤ spinSector n j2 := by
        unfold spinSector
        have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
        have hle : pathSpace p m2 ≤ casimirEigenspace n ((⟨n - 1, by omega⟩ : Fin n).1 + 1)
            (p ⟨n - 1, by omega⟩) :=
          inf_le_left.trans (iInf_le (fun k : Fin n => casimirEigenspace n ((k : ℕ) + 1) (p k))
            ⟨n - 1, by omega⟩)
        rwa [hn1, hpend] at hle
      exact le_inf h1 inf_le_right
    · intro ψ hψ
      set T : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
        ⨆ (p : Fin n → ℕ) (_ : IsPath p ∧ p ⟨n - 1, by omega⟩ = j2), pathSpace p m2
      set S_rest : Finset ((Fin n → ℕ) × ℤ) :=
        S.filter (fun x => ¬ (x.1 ⟨n - 1, by omega⟩ = j2 ∧ x.2 = m2))
      set R : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
        ⨆ x ∈ S_rest, pathSpace x.1 x.2
      have hT_sup_R : T ⊔ R = ⊤ := by
        refine le_antisymm le_top ?_
        rw [← htop]
        refine iSup₂_le fun x hx => ?_
        by_cases hc : x.1 ⟨n - 1, by omega⟩ = j2 ∧ x.2 = m2
        · refine le_trans ?_ le_sup_left
          have hp := ((hmemS x).mp hx).1
          rw [hc.2]
          exact le_iSup₂ (f := fun p (_ : IsPath p ∧ p ⟨n - 1, by omega⟩ = j2) => pathSpace p m2)
            x.1 ⟨hp, hc.1⟩
        · refine le_trans ?_ le_sup_right
          exact le_iSup₂ (f := fun y (_ : y ∈ S_rest) => pathSpace y.1 y.2) x
            (Finset.mem_filter.mpr ⟨hx, hc⟩)
      have hψ_orth_R : ∀ w ∈ R, inner ℂ ψ w = 0 := by
        have hle : R ≤ (Submodule.span ℂ {ψ})ᗮ := by
          refine iSup₂_le fun x hx => ?_
          have hnot := (Finset.mem_filter.mp hx).2
          have horth : pathSpace x.1 x.2 ⟂ dfs n j2 m2 := by
            by_cases h1 : x.1 ⟨n - 1, by omega⟩ = j2
            · have h2 : x.2 ≠ m2 := fun heq => hnot ⟨h1, heq⟩
              exact (szEigenspace_orthogonal n x.2 m2 h2).mono inf_le_right inf_le_right
            · have hle_x : pathSpace x.1 x.2 ≤ spinSector n (x.1 ⟨n - 1, by omega⟩) := by
                unfold spinSector
                have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
                have h : pathSpace x.1 x.2 ≤ casimirEigenspace n ((⟨n - 1, by omega⟩ : Fin n).1 + 1)
                    (x.1 ⟨n - 1, by omega⟩) :=
                  inf_le_left.trans (iInf_le (fun k : Fin n => casimirEigenspace n ((k : ℕ) + 1) (x.1 k))
                    ⟨n - 1, by omega⟩)
                rwa [hn1] at h
              exact (casimirEigenspace_orthogonal n n (x.1 ⟨n - 1, by omega⟩) j2 h1).mono
                hle_x inf_le_left
          intro w hw z hz
          rw [Submodule.mem_span_singleton] at hz
          rcases hz with ⟨c, rfl⟩
          rw [inner_smul_left]
          have : inner ℂ ψ w = 0 := Submodule.isOrtho_iff_inner_eq.mp horth.symm ψ hψ w hw
          simp [this]
        intro w hw
        exact hle hw ψ (Submodule.mem_span_singleton_self ψ)
      have hT_orth_R : T ⟂ R := by
        rw [Submodule.isOrtho_iff_le]
        refine iSup₂_le fun p ⟨_, hpend⟩ => ?_
        refine Submodule.isOrtho_iff_le.mp ?_
        rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le]
        refine iSup₂_le fun x hx => ?_
        have hnot := (Finset.mem_filter.mp hx).2
        have hne : p ≠ x.1 ∨ m2 ≠ x.2 := by
          by_contra h
          push Not at h
          exact hnot ⟨by rw [← h.1, hpend], h.2.symm⟩
        exact Submodule.isOrtho_iff_le.mp (pathSpace_orthogonal_of_ne hne).symm
      have hmem : ψ ∈ T ⊔ R := hT_sup_R.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem with ⟨t, ht, r, hr, htr⟩
      have hr0 : r = 0 := by
        have h1 : inner ℂ ψ r = 0 := hψ_orth_R r hr
        have h2 : inner ℂ t r = 0 := Submodule.isOrtho_iff_inner_eq.mp hT_orth_R t ht r hr
        rw [← htr, inner_add_left, h2, zero_add] at h1
        exact inner_self_eq_zero.mp h1
      rw [← htr, hr0, add_zero]
      exact ht
